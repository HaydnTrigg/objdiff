//! Logical function diff (`functionRelocDiffs.logical`).
//!
//! Two aligned rows match when they do the same thing, even if they are written differently:
//!
//! - Registers are compared by where their value comes from, not by name. Every register read
//!   must get its value from the same row on both sides (or, at function entry, from the same
//!   argument register; entry values of callee-saved registers are interchangeable). So a
//!   function that keeps a value in esi where the other keeps it in ebx matches, and so do
//!   different choices for different live ranges.
//! - At a call, argument registers loaded since the previous call and not read since must come
//!   from the same row on both sides (a swapped `mov eax, A` / `mov edx, B` is a real
//!   difference). The same goes for the return register at a return.
//! - Short runs of instructions that do not depend on each other may be in a different order,
//!   and a single instruction may move a few rows past instructions it does not depend on
//!   (the strict diff shows that as a deletion on one side and an insertion on the other).
//!   Registers that are not renamed (esp, the x87 register stack) count as dependencies, so
//!   x87 instructions keep their order among themselves.
//!
//! Register values are tracked in instruction order. Code after a return or an unconditional
//! jump is reached only through branches, so when both sides branch there from the same
//! earlier rows it starts from the registers at those branches (a register they disagree on
//! comes from the join). Rows a loop branches back to, and jump table targets, keep the
//! registers in instruction order, which is enough because both sides have the same shape
//! wherever this matters.

use alloc::{collections::BTreeMap, vec, vec::Vec};
use core::ops::Range;

use anyhow::{Context, Result};

use super::{
    DiffObjConfig, InstructionDiffKind, InstructionDiffRow,
    code::{PENALTY_REG_DIFF, branch_dest_reloc_eq, reloc_eq},
};
use crate::{
    arch::{LogicalAbi, LogicalFlow, LogicalFlowKind},
    obj::{InstructionArg, Object, ParsedInstruction, ResolvedInstructionRef},
};

/// Longest run of instructions that may be reordered.
const MAX_WINDOW: usize = 4;

/// Farthest (in rows) a single instruction may move past instructions it does not depend on.
const MAX_MOVE: usize = 8;

struct Ins<'a> {
    resolved: ResolvedInstructionRef<'a>,
    parsed: ParsedInstruction,
    flow: LogicalFlow,
}

fn load<'a>(
    obj: &'a Object,
    symbol_idx: usize,
    rows: &[InstructionDiffRow],
    diff_config: &DiffObjConfig,
) -> Result<Vec<Option<Ins<'a>>>> {
    rows.iter()
        .map(|row| {
            let Some(ins_ref) = row.ins_ref else { return Ok(None) };
            let resolved = obj
                .resolve_instruction_ref(symbol_idx, ins_ref)
                .context("Failed to resolve instruction")?;
            let parsed = obj.arch.process_instruction(resolved, diff_config)?;
            let flow = obj.arch.logical_flow(resolved, diff_config)?;
            Ok(Some(Ins { resolved, parsed, flow }))
        })
        .collect()
}

/// Where a register's value comes from: the routine's caller, the row (left-side index)
/// that wrote it, or the join at a row (left-side index) reached by branches that bring
/// different values.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
enum Origin {
    Entry,
    Row(usize),
    Join(usize),
}

#[derive(Debug, Copy, Clone)]
struct Def {
    origin: Origin,
    /// Read since it was written
    consumed: bool,
}

const ENTRY: Def = Def { origin: Origin::Entry, consumed: false };

#[derive(Default, Clone)]
struct Registers {
    defs: BTreeMap<u8, Def>,
    last_call: Option<usize>,
}

impl Registers {
    fn def(&self, family: u8) -> Def { self.defs.get(&family).copied().unwrap_or(ENTRY) }

    /// The value in `family` if it was loaded since the last call and not read yet: a likely
    /// call argument or return value.
    fn pending(&self, family: u8) -> Option<usize> {
        match self.def(family) {
            Def { origin: Origin::Row(row), consumed: false }
                if self.last_call.is_none_or(|call| row > call) =>
            {
                Some(row)
            }
            _ => None,
        }
    }

    fn apply(&mut self, row: usize, flow: &LogicalFlow, abi: &LogicalAbi) {
        for read in &flow.reads {
            self.defs.entry(read.family).or_insert(ENTRY).consumed = true;
        }
        match flow.kind {
            LogicalFlowKind::Call => {
                for &family in abi.call_registers {
                    self.defs.insert(family, Def { origin: Origin::Row(row), consumed: false });
                }
                self.last_call = Some(row);
            }
            LogicalFlowKind::Return => self.last_call = Some(row),
            LogicalFlowKind::Normal | LogicalFlowKind::Branch | LogicalFlowKind::Jump => {}
        }
        for write in &flow.writes {
            self.defs.insert(write.family, Def { origin: Origin::Row(row), consumed: false });
        }
    }
}

struct Logic<'a> {
    left_obj: &'a Object,
    right_obj: &'a Object,
    left: Vec<Option<Ins<'a>>>,
    right: Vec<Option<Ins<'a>>>,
    left_rows: &'a [InstructionDiffRow],
    right_rows: &'a [InstructionDiffRow],
    abi: LogicalAbi,
    diff_config: &'a DiffObjConfig,
}

impl Logic<'_> {
    /// Left row `i` and right row `j` are the same instruction up to register names.
    /// `left_of` maps right rows to the left rows they are paired with (for branch targets).
    fn args_equal(&self, i: usize, j: usize, left_of: &[usize]) -> bool {
        let (Some(l), Some(r)) = (&self.left[i], &self.right[j]) else { return false };
        if l.resolved.ins_ref.opcode != r.resolved.ins_ref.opcode
            || l.parsed.mnemonic != r.parsed.mnemonic
            || l.parsed.args.len() != r.parsed.args.len()
        {
            return false;
        }
        if l.resolved.code == r.resolved.code
            && reloc_eq(self.left_obj, self.right_obj, l.resolved, r.resolved, self.diff_config)
        {
            // Same bytes: equal as in the strict diff (registers are still checked by flow)
            return true;
        }
        let relax = self.diff_config.relax_reloc_diffs();
        l.parsed.args.iter().zip(&r.parsed.args).all(|(a, b)| match (a, b) {
            (InstructionArg::Value(x), InstructionArg::Value(y)) => {
                x.loose_eq(y)
                    || match (
                        self.left_obj.arch.logical_register(a),
                        self.right_obj.arch.logical_register(b),
                    ) {
                        // Which register is checked by where its value comes from
                        (Some(ra), Some(rb)) => ra.part == rb.part,
                        _ => false,
                    }
            }
            (InstructionArg::Reloc, InstructionArg::Reloc) => {
                reloc_eq(self.left_obj, self.right_obj, l.resolved, r.resolved, self.diff_config)
            }
            (InstructionArg::BranchDest(_), InstructionArg::BranchDest(_)) => {
                let left_target = self.left_rows[i].branch_to.as_ref().map(|b| b.ins_idx as usize);
                let right_target = self.right_rows[j]
                    .branch_to
                    .as_ref()
                    .and_then(|b| left_of.get(b.ins_idx as usize).copied());
                left_target == right_target
            }
            (InstructionArg::Reloc, InstructionArg::BranchDest(dest)) => branch_dest_reloc_eq(
                self.left_obj,
                l.resolved,
                self.right_obj,
                r.resolved,
                *dest,
                true,
            ),
            (InstructionArg::BranchDest(dest), InstructionArg::Reloc) => {
                relax
                    || branch_dest_reloc_eq(
                        self.right_obj,
                        r.resolved,
                        self.left_obj,
                        l.resolved,
                        *dest,
                        false,
                    )
            }
            (InstructionArg::Value(_), InstructionArg::Reloc) => relax,
            _ => false,
        })
    }

    fn origin_eq(&self, l: Origin, r: Origin, l_family: u8, r_family: u8) -> bool {
        match (l, r) {
            (Origin::Row(a), Origin::Row(b)) | (Origin::Join(a), Origin::Join(b)) => a == b,
            (Origin::Entry, Origin::Entry) => {
                l_family == r_family
                    || (self.abi.callee_saved.contains(&l_family)
                        && self.abi.callee_saved.contains(&r_family))
            }
            _ => false,
        }
    }

    /// Both instructions read values from the same places.
    fn flow_equal(&self, l: &LogicalFlow, r: &LogicalFlow, ls: &Registers, rs: &Registers) -> bool {
        if l.kind != r.kind || l.reads.len() != r.reads.len() {
            return false;
        }
        let reads_ok = l.reads.iter().zip(&r.reads).all(|(a, b)| {
            a.part == b.part
                && self.origin_eq(
                    ls.def(a.family).origin,
                    rs.def(b.family).origin,
                    a.family,
                    b.family,
                )
        });
        if !reads_ok {
            return false;
        }
        let boundary: &[u8] = match l.kind {
            LogicalFlowKind::Call => self.abi.call_registers,
            LogicalFlowKind::Return => self.abi.return_registers,
            LogicalFlowKind::Normal | LogicalFlowKind::Branch | LogicalFlowKind::Jump => &[],
        };
        boundary.iter().all(|&family| {
            let (pl, pr) = (ls.pending(family), rs.pending(family));
            pl.is_none() && pr.is_none() || pl == pr
        })
    }

    /// Walk the rows in left order with right row `partner[i]` against left row `i`; returns
    /// which left rows match.
    fn simulate(&self, partner: &[usize], left_of: &[usize]) -> Vec<bool> {
        let n = partner.len();
        let mut ls = Registers::default();
        let mut rs = Registers::default();
        // The registers at each branch (by the side's own row), for the rows it jumps to
        let mut left_at_branch = vec![None; n];
        let mut right_at_branch = vec![None; n];
        let (left_after_jump, right_after_jump) = (after_jump(&self.left), after_jump(&self.right));
        let mut equal = vec![false; n];
        for (i, &j) in partner.iter().enumerate() {
            // Code after a return or jump is only reached through branches: it sees their
            // registers, when both sides branch there from the same rows
            if j == i && left_after_jump[i] && right_after_jump[j] {
                let left_from = branch_sources(&self.left_rows[i], i, |s| s);
                let right_from = branch_sources(&self.right_rows[j], j, |s| left_of[s]);
                if !left_from.is_empty()
                    && left_from == right_from
                    && let (Some(l), Some(r)) = (
                        join(&self.left_rows[i], &left_at_branch, i, i),
                        join(&self.right_rows[j], &right_at_branch, j, i),
                    )
                {
                    ls = l;
                    rs = r;
                }
            }
            let (l, r) = (&self.left[i], &self.right[j]);
            if let (Some(l), Some(r)) = (l, r) {
                equal[i] =
                    self.args_equal(i, j, left_of) && self.flow_equal(&l.flow, &r.flow, &ls, &rs);
            }
            if let Some(l) = l {
                ls.apply(i, &l.flow, &self.abi);
            }
            if let Some(r) = r {
                rs.apply(i, &r.flow, &self.abi);
            }
            if self.left_rows[i].branch_to.is_some() {
                left_at_branch[i] = Some(ls.clone());
            }
            if self.right_rows[j].branch_to.is_some() {
                right_at_branch[j] = Some(rs.clone());
            }
        }
        equal
    }

    /// The instructions of one side in `range` can run in any order.
    fn independent(&self, side: &[Option<Ins>], range: Range<usize>) -> bool {
        let flows = range.filter_map(|t| side[t].as_ref().map(|ins| &ins.flow)).collect::<Vec<_>>();
        flows.iter().enumerate().all(|(x, fx)| {
            fx.kind == LogicalFlowKind::Normal
                && flows.iter().enumerate().all(|(y, fy)| x == y || !writes_into(fx, fy))
        })
    }

    /// The instruction of `side` at row `from` can move to row `to`: it and every instruction
    /// it passes are plain instructions that do not depend on each other.
    fn movable(&self, side: &[Option<Ins>], from: usize, to: usize) -> bool {
        let Some(moved) = &side[from] else { return false };
        let between = if from < to { from + 1..to + 1 } else { to..from };
        moved.flow.kind == LogicalFlowKind::Normal
            && between.filter_map(|t| side[t].as_ref()).all(|other| {
                other.flow.kind == LogicalFlowKind::Normal
                    && !writes_into(&moved.flow, &other.flow)
                    && !writes_into(&other.flow, &moved.flow)
            })
    }

    /// An instruction the strict diff left unpaired on one side (a deletion at left row `a`
    /// or an insertion at right row `a`) that is the same instruction as one unpaired on the
    /// other side a few rows away, moved past instructions it does not depend on. Returns the
    /// window covering both rows, with the two rows' partners swapped.
    fn find_move(&self, a: usize, covered: &[bool]) -> Option<(Range<usize>, Vec<usize>)> {
        let n = self.left.len();
        let identity = (0..n).collect::<Vec<_>>();
        let left_only = self.left[a].is_some() && self.right[a].is_none();
        let right_only = self.left[a].is_none() && self.right[a].is_some();
        if !left_only && !right_only {
            return None;
        }
        for b in a + 1..n.min(a + 1 + MAX_MOVE) {
            if covered[b] {
                break;
            }
            // Nothing may branch into the rows the instruction moves across
            if self.left_rows[b].branch_from.is_some() || self.right_rows[b].branch_from.is_some() {
                break;
            }
            let pair = if left_only {
                self.left[b].is_none() && self.right[b].is_some()
            } else {
                self.left[b].is_some() && self.right[b].is_none()
            };
            if !pair {
                continue;
            }
            // Left row `l` (deleted) pairs with right row `r` (inserted)
            let (l, r) = if left_only { (a, b) } else { (b, a) };
            if self.args_equal(l, r, &identity)
                && self.movable(&self.left, l, r)
                && self.movable(&self.right, r, l)
            {
                let mut order = (a..=b).collect::<Vec<_>>();
                order.swap(0, b - a);
                return Some((a..b + 1, order));
            }
        }
        None
    }

    /// Runs of rows that line up only when the right side is reordered, with the order.
    fn find_windows(&self) -> Vec<(Range<usize>, Vec<usize>)> {
        let n = self.left.len();
        let identity = (0..n).collect::<Vec<_>>();
        let mut windows = Vec::new();
        let mut i = 0;
        while i < n {
            let start_ok = self.left_rows[i].kind != InstructionDiffKind::None
                && self.left[i].is_some()
                && self.right[i].is_some()
                && !self.args_equal(i, i, &identity);
            if !start_ok {
                i += 1;
                continue;
            }
            let mut found = None;
            for len in 2..=MAX_WINDOW.min(n - i) {
                let range = i..i + len;
                // Every row present on both sides, nothing branches into the middle
                if range.clone().any(|t| self.left[t].is_none() || self.right[t].is_none())
                    || (i + 1..i + len).any(|t| {
                        self.left_rows[t].branch_from.is_some()
                            || self.right_rows[t].branch_from.is_some()
                    })
                {
                    break;
                }
                let Some(order) = self.permutation(range.clone(), &identity) else { continue };
                if self.independent(&self.left, range.clone())
                    && self.independent(&self.right, range.clone())
                {
                    found = Some((range, order));
                    break;
                }
            }
            match found {
                Some((range, order)) => {
                    i = range.end;
                    windows.push((range, order));
                }
                None => i += 1,
            }
        }
        // Then single instructions that moved: a deletion and an insertion of the same thing
        let mut covered = vec![false; n];
        for (range, _) in &windows {
            covered[range.clone()].fill(true);
        }
        let mut a = 0;
        while a < n {
            match (!covered[a]).then(|| self.find_move(a, &covered)).flatten() {
                Some((range, order)) => {
                    covered[range.clone()].fill(true);
                    a = range.end;
                    windows.push((range, order));
                }
                None => a += 1,
            }
        }
        windows
    }

    /// A pairing of the left rows in `range` with the right rows in `range` (right row for
    /// each left row) under which each pair is the same instruction.
    fn permutation(&self, range: Range<usize>, identity: &[usize]) -> Option<Vec<usize>> {
        fn search(
            ctx: &Logic,
            range: &Range<usize>,
            identity: &[usize],
            order: &mut Vec<usize>,
            used: &mut Vec<bool>,
        ) -> bool {
            let i = range.start + order.len();
            if i == range.end {
                return true;
            }
            for (k, j) in range.clone().enumerate() {
                if used[k] || !ctx.args_equal(i, j, identity) {
                    continue;
                }
                used[k] = true;
                order.push(j);
                if search(ctx, range, identity, order, used) {
                    return true;
                }
                order.pop();
                used[k] = false;
            }
            false
        }
        let mut order = Vec::with_capacity(range.len());
        let mut used = vec![false; range.len()];
        search(self, &range, identity, &mut order, &mut used).then_some(order)
    }
}

/// For each row of one side: the instruction before it (on that side) is a return or an
/// unconditional jump, so it is reached only through branches.
fn after_jump(side: &[Option<Ins>]) -> Vec<bool> {
    let mut out = vec![false; side.len()];
    let mut ended = false;
    for (t, ins) in side.iter().enumerate() {
        if let Some(ins) = ins {
            out[t] = ended;
            ended = matches!(ins.flow.kind, LogicalFlowKind::Return | LogicalFlowKind::Jump);
        }
    }
    out
}

/// The rows (of the row's own side) that branch to `row`, through `map` (to left-side
/// indices), sorted. Empty when one of them comes after `own` (a loop): the registers at that
/// branch are not known yet.
fn branch_sources(
    row: &InstructionDiffRow,
    own: usize,
    map: impl Fn(usize) -> usize,
) -> Vec<usize> {
    let sources = row.branch_from.iter().flat_map(|from| &from.ins_idx).map(|&src| src as usize);
    if sources.clone().any(|src| src >= own) {
        return Vec::new();
    }
    let mut out = sources.map(map).collect::<Vec<_>>();
    out.sort_unstable();
    out
}

/// The registers at `row` (row `own` of its side, left-side index `at`) when it is reached
/// only through branches: those of the earlier branches to it, a register that differs
/// between them coming from the join. None when no earlier branch jumps there (a loop head
/// or a jump table target): the walk then keeps the registers in instruction order.
fn join(
    row: &InstructionDiffRow,
    at_branch: &[Option<Registers>],
    own: usize,
    at: usize,
) -> Option<Registers> {
    let from = row.branch_from.as_ref()?;
    let states = from
        .ins_idx
        .iter()
        .map(|&src| src as usize)
        .filter(|&src| src < own)
        .filter_map(|src| at_branch.get(src).and_then(Option::as_ref))
        .collect::<Vec<_>>();
    let (first, rest) = states.split_first()?;
    let mut joined = (*first).clone();
    for state in rest {
        let families = joined.defs.keys().chain(state.defs.keys()).copied().collect::<Vec<_>>();
        for family in families {
            let (a, b) = (joined.def(family), state.def(family));
            let origin = if a.origin == b.origin { a.origin } else { Origin::Join(at) };
            joined.defs.insert(family, Def { origin, consumed: a.consumed || b.consumed });
        }
        joined.last_call = joined.last_call.max(state.last_call);
    }
    Some(joined)
}

/// `a` changes something `b` reads or changes (a register, the memory, the flags), so the two
/// cannot swap places.
fn writes_into(a: &LogicalFlow, b: &LogicalFlow) -> bool {
    a.writes.iter().any(|w| b.reads.iter().chain(&b.writes).any(|o| o.family == w.family))
        || a.fixed_writes.iter().any(|w| b.fixed_reads.contains(w) || b.fixed_writes.contains(w))
        || a.writes_memory && (b.reads_memory || b.writes_memory)
        || a.writes_flags && (b.reads_flags || b.writes_flags)
}

/// Rework the strict diff of a function into the logical one. `row_penalty` holds the strict
/// score of each row. Returns the new score, or None when the architecture has no logical diff.
pub(crate) fn logical_diff(
    left_obj: &Object,
    right_obj: &Object,
    left_symbol_idx: usize,
    right_symbol_idx: usize,
    left_rows: &mut [InstructionDiffRow],
    right_rows: &mut [InstructionDiffRow],
    row_penalty: &[u64],
    diff_config: &DiffObjConfig,
) -> Result<Option<u64>> {
    let (Some(abi), Some(_)) = (left_obj.arch.logical_abi(), right_obj.arch.logical_abi()) else {
        return Ok(None);
    };
    let n = left_rows.len();
    let (equal, partner) = {
        let ctx = Logic {
            left_obj,
            right_obj,
            left: load(left_obj, left_symbol_idx, left_rows, diff_config)?,
            right: load(right_obj, right_symbol_idx, right_rows, diff_config)?,
            left_rows,
            right_rows,
            abi,
            diff_config,
        };
        let mut windows = ctx.find_windows();
        loop {
            let mut partner = (0..n).collect::<Vec<_>>();
            for (range, order) in &windows {
                for (i, &j) in range.clone().zip(order) {
                    partner[i] = j;
                }
            }
            let mut left_of = vec![0; n];
            for (i, &j) in partner.iter().enumerate() {
                left_of[j] = i;
            }
            let equal = ctx.simulate(&partner, &left_of);
            // A reordering only stands if it makes the whole run match
            let before = windows.len();
            windows.retain(|(range, _)| {
                range
                    .clone()
                    .all(|i| equal[i] || ctx.left[i].is_none() && ctx.right[partner[i]].is_none())
            });
            if windows.len() == before {
                break (equal, partner);
            }
        }
    };

    let mut score = 0;
    for (i, &j) in partner.iter().enumerate() {
        if equal[i] || left_rows[i].ins_ref.is_none() && right_rows[j].ins_ref.is_none() {
            // Equal, or the empty halves of the rows a moved instruction left
            for row in [&mut left_rows[i], &mut right_rows[j]] {
                row.kind = InstructionDiffKind::None;
                row.arg_diff.clear();
            }
        } else if left_rows[i].kind == InstructionDiffKind::None
            && left_rows[i].ins_ref.is_some()
            && right_rows[j].ins_ref.is_some()
        {
            // Same text, but a register holds a different value
            left_rows[i].kind = InstructionDiffKind::ArgMismatch;
            right_rows[j].kind = InstructionDiffKind::ArgMismatch;
            score += PENALTY_REG_DIFF;
        } else {
            score += row_penalty[i];
        }
    }
    Ok(Some(score))
}
