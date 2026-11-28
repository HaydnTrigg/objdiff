"""Generate base.obj / target.obj for diff_x86_branch_reloc (python gen.py, from this directory).

The shape of an MSVC (VC6) EH unwind funclet with inner labels against a delinked target:

  $L100:  cmp dword ptr [ebp-0x10], 0
          je $L101
          mov eax, [ebp-0x10]
          add eax, 4
          mov [ebp-0x14], eax
          jmp $L102
  $L101:  mov dword ptr [ebp-0x14], 0
  $L102:  mov ecx, [ebp-0x14]
          jmp ??1Foo@@QAE@XZ

base.obj (the compiler): one .text$x section, $L100 / $L101 / $L102 are label symbols (storage class 6); the
je / jmp to the labels are plain displacements with no relocation, only the jmp to the destructor has one.
target.obj (delinked and split): one .text section, the three parts are static functions; every branch
between them is a REL32 relocation to the label's symbol with a zero displacement.
$L200 / $L201 / $L202 repeat the funclet, but base's je goes to $L202 instead of $L201: a real difference
that must stay one.
"""
import struct

EXT = b"??1Foo@@QAE@XZ"


def funclet(je_disp, jmp_disp):
    return (bytes([0x83, 0x7D, 0xF0, 0x00]) + b"\x0f\x84" + struct.pack("<i", je_disp)
            + bytes([0x8B, 0x45, 0xF0, 0x83, 0xC0, 0x04, 0x89, 0x45, 0xEC]) + b"\xe9" + struct.pack("<i", jmp_disp)
            + bytes([0xC7, 0x45, 0xEC, 0, 0, 0, 0])
            + bytes([0x8B, 0x4D, 0xEC]) + b"\xe9" + struct.pack("<i", 0))


# offsets inside one funclet
P1, P2, SIZE = 24, 31, 39          # $L101, $L102, end
JE_FIELD, JMP_FIELD, EXT_FIELD = 6, 20, 35


def coff(section, code, symbols, relocs):
    """symbols: (name, value, section, type, class); relocs: (offset, symbol index, type)."""
    strtab = b""
    nsym = len(symbols) + 1                      # + the section symbol's aux record
    hdr = 20
    sec = 40
    raw = hdr + sec
    rel = raw + len(code)
    symp = rel + 10 * len(relocs)
    out = struct.pack("<HHIIIHH", 0x14C, 1, 0, symp, nsym, 0, 0)
    out += section.ljust(8, b"\0") + struct.pack("<IIIIIIHHI", 0, 0, len(code), raw, rel, 0, len(relocs), 0,
                                                 0x60500020)
    out += code
    for off, si, typ in relocs:
        out += struct.pack("<IIH", off, si, typ)
    for name, value, secno, typ, cls in symbols:
        if len(name) <= 8:
            nm = name.ljust(8, b"\0")
        else:
            nm = struct.pack("<II", 0, 4 + len(strtab))
            strtab += name + b"\0"
        aux = 1 if cls == 3 and name == section else 0
        out += nm + struct.pack("<IhHBB", value, secno, typ, cls, aux)
        if aux:
            out += struct.pack("<IHHIHB3x", len(code), len(relocs), 0, 0, 0, 0)
    out += struct.pack("<I", 4 + len(strtab)) + strtab
    return out


def main():
    # symbol 0: section (1: its aux record), 2: external destructor, then the labels
    labels = [b"$L100", b"$L101", b"$L102", b"$L200", b"$L201", b"$L202"]
    offs = [0, P1, P2, SIZE, SIZE + P1, SIZE + P2]
    idx = dict((n, i + 3) for i, n in enumerate(labels))

    # base: plain displacements to the labels; the second funclet's je goes to $L202
    base_code = funclet(P1 - (JE_FIELD + 4), P2 - (JMP_FIELD + 4)) + funclet(P2 - (JE_FIELD + 4), P2 - (JMP_FIELD + 4))
    base_syms = [(b".text$x", 0, 1, 0, 3), (EXT, 0, 0, 0x20, 2)] + [(n, o, 1, 0, 6) for n, o in zip(labels, offs)]
    base_rel = [(EXT_FIELD, 2, 0x14), (SIZE + EXT_FIELD, 2, 0x14)]
    open("base.obj", "wb").write(coff(b".text$x", base_code, base_syms, base_rel))

    # target: relocations to the label symbols, zero displacements
    target_code = funclet(0, 0) + funclet(0, 0)
    target_syms = [(b".text", 0, 1, 0, 3), (EXT, 0, 0, 0x20, 2)] + [(n, o, 1, 0x20, 3) for n, o in zip(labels, offs)]
    target_rel = [(JE_FIELD, idx[b"$L101"], 0x14), (JMP_FIELD, idx[b"$L102"], 0x14), (EXT_FIELD, 2, 0x14),
                  (SIZE + JE_FIELD, idx[b"$L201"], 0x14), (SIZE + JMP_FIELD, idx[b"$L202"], 0x14),
                  (SIZE + EXT_FIELD, 2, 0x14)]
    open("target.obj", "wb").write(coff(b".text", target_code, target_syms, target_rel))


if __name__ == "__main__":
    main()
