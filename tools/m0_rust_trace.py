"""Produce candidate Lean rows for the linked RISC-V early boot parser.

This is a convenience for extracting a trace. The Lean checker re-decodes
every fetched word with Sail, checks it against the ELF, and verifies the
branch targets, execution, and memory conditions with MachCSL. No Python
calculation is a proof premise.
"""

from __future__ import annotations

import argparse
import re
import shutil
import struct
import subprocess
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

MASK = 2**64 - 1
KERNEL = 0xFFFFFFFF00000000
LINEAR = 0xFFFF800000000000
DTB = 0x87E00000
START = KERNEL + 0x80258C22
NAMES = ("zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 "
         "s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6").split()
LOAD = {"lb": 1, "lbu": 1, "lh": 2, "lhu": 2, "lw": 4, "lwu": 4, "ld": 8}
STORE = {"sb": 1, "sh": 2, "sw": 4, "sd": 8}
BRANCH = {"bltu", "bgeu", "blt", "bge", "beq", "bne"}


def signed(x: int, bits: int = 64) -> int:
    sign = 1 << (bits - 1)
    return (x % (2 * sign) ^ sign) - sign


def objdump() -> Path:
    if exe := shutil.which("llvm-objdump"):
        return Path(exe)
    root = Path.home() / ".rustup" / "toolchains"
    for p in sorted(root.glob("*/lib/rustlib/*/bin/llvm-objdump*")):
        if p.is_file():
            return p
    raise SystemExit("Provide --objdump or install Rust's llvm-tools component")


@dataclass(frozen=True)
class Insn:
    pc: int
    width: int
    word: int
    name: str
    args: tuple[int, ...]
    rvc: str = ""

    def action(self) -> str:
        op, a = self.name, self.args
        d = a[0]
        if op in LOAD:
            return f".load .{op} {d} {a[2]} {a[1] % 4096}"
        if op in STORE:
            return f".store .{op} {a[2]} {d} {a[1] % 4096}"
        if op in BRANCH:
            return f".core (.simple (.branch .{op.upper()} {d} {a[1]} {(a[2] - self.pc) % 8192}))"
        if op == "jal":
            return f".jump {d} {(a[1] - self.pc) % 2**21}"
        if op == "jalr":
            return f".core (.jalr {d} {a[2]} {a[1] % 4096})"
        if op == "fence":
            return f".core (.fence 0 {d} {a[1]} 0 0)"
        args = list(a)
        if op in {"addi", "andi", "ori", "addiw", "xori", "sltiu"}:
            args[2] %= 4096
        elif op in {"lui", "auipc"}:
            args[1] %= 2**20
        operands = " ".join(map(str, args))
        if op in {"andi", "xor", "or"}:
            return f".core (.{op} {operands})"
        if op in {"sltu", "sltiu", "addiw", "slliw", "srliw", "srai", "addw", "subw", "mul", "mulhu", "xori"}:
            return f".alu {d} (.{op} {args[1]} {args[2]})"
        return f".core (.simple (.{op} {operands}))"

    def lean(self) -> str:
        if self.rvc:
            return f"shortAt {self.pc:#018x} {self.word:#010x} (.{self.rvc}) ({self.action()})"
        return f"baseAt {self.pc:#018x} {self.word:#010x} ({self.action()})"


def decode(pc: int, w: int, op: str, args: str) -> Insn:
    def operand(x: str) -> int:
        if x in NAMES:
            return NAMES.index(x)
        if op == "fence":
            return sum(1 << "wroi".index(ch) for ch in x if ch in "wroi")
        return int(x, 0)

    a = tuple(operand(x) for x in re.split(r"[\s,()]+", args.strip()) if x)
    if not op.startswith("c."):
        return Insn(pc, 4, w, op, a)
    op = op[2:]
    raw = "C_" + op.upper()
    d, k = a[0], a[1] if len(a) > 1 else 0
    if op in ("li", "addi", "addiw", "lui", "slli"):
        raw += f" ({k % 64}, .Regidx {d})"
        if op == "li":
            op, a = "addi", (d, 0, k)
        elif op != "lui":
            a = (d, d, k)
    elif op == "addi16sp":
        raw += f" {(k // 16) % 64}"
        op, a = "addi", (2, 2, k)
    elif op == "addi4spn":
        raw += f" (.Cregidx {d-8}, {a[2] // 4})"
        op = "addi"
    elif op in ("andi", "srli", "srai"):
        raw += f" ({k % 64}, .Cregidx {d-8})"
        a = (d, d, k)
    elif op in ("mv", "add"):
        raw += f" (.Regidx {d}, .Regidx {k})"
        op, a = "add", (d, 0 if op == "mv" else d, k)
    elif op in ("or", "and", "sub", "xor", "addw", "subw"):
        raw += f" (.Cregidx {d-8}, .Cregidx {k-8})"
        a = (d, d, k)
    elif op in ("beqz", "bnez"):
        raw += f" ({((k-pc)//2) % 256}, .Cregidx {d-8})"
        op, a = op[:-1], (d, 0, k)
    elif op in ("jr", "jalr"):
        raw += f" (.Regidx {d})"
        op, a = "jalr", (int(op == "jalr"), 0, d)
    elif op == "j":
        raw += f" {((d-pc)//2) % 2048}"
        op, a = "jal", (0, d)
    elif op in ("ld", "lw", "sd", "sw", "ldsp", "lwsp", "sdsp", "swsp"):
        imm = k // (8 if op[1] == "d" else 4)
        if op.endswith("sp"):
            raw += f" ({imm}, .Regidx {d})"
            op = op[:-2]
        else:
            raw += f" ({imm}, .Cregidx {a[2]-8}, .Cregidx {d-8})"
    else:
        raise ValueError(f"unsupported compressed instruction {op} at {pc:#x}")
    return Insn(pc, 2, w, op, a, raw)


class Candidate:
    def __init__(self, elf: Path, dtb: Path, exe: Path):
        data = elf.read_bytes()
        self.mem: dict[int, int] = {}
        phoff = struct.unpack_from("<Q", data, 32)[0]
        for idx in range(struct.unpack_from("<H", data, 56)[0]):
            kind, _, off, _, pa, sz, memsz, _ = struct.unpack_from("<IIQQQQQQ", data, phoff + 56*idx)
            if kind == 1:
                self.mem.update(enumerate(data[off:off+sz].ljust(memsz, b"\0"), pa))
        tree = dtb.read_bytes()
        header = struct.unpack_from(">10I", tree)
        self.mem.update(enumerate(tree, DTB))
        self.mem.update(enumerate(struct.pack("<QQ10I", LINEAR + DTB, header[1], *header), 0x8028C1F0))
        self.mem[0x8028C228] = 2
        self.mem[0x8028F5B0] = 1
        output = subprocess.check_output(
            [str(exe), "-d", "-j", ".text", "-M", "no-aliases", str(elf)], text=True)
        self.dis = {int(pc, 16): (op, args.split(" <")[0]) for pc, op, args in
                    re.findall(r"^([a-f0-9]{16}):\s+[a-f0-9]+\s+(\S+)[ \t]+([^\n]*)", output, re.M)}
        self.regs = [0] * 32
        self.regs[2] = KERNEL + 0x80241E70
        self.regs[8] = KERNEL + 0x8028C540
        self.regs[9] = KERNEL + 0x8028F5B0
        self.regs[11] = DTB
        self.regs[18] = 0x3000
        self.pc = START
        self.rows: list[Insn] = []
        self.loads: set[int] = set()
        self.stores: set[int] = set()

    def step(self) -> None:
        pc = self.pc
        word = sum(self.mem[pc - KERNEL + j] << (8*j) for j in range(4))
        line = decode(pc, word, *self.dis[pc])
        self.rows.append(line)
        self.pc += line.width
        op, args = line.name, line.args
        r = self.regs
        d = args[0]
        if op in LOAD or op in STORE:
            addr = (r[args[2]] + args[1]) & MASK
            pa = addr - (KERNEL if addr >= KERNEL else LINEAR)
            if op in STORE:
                for j in range(STORE[op]):
                    self.stores.add(pa+j)
                    self.mem[pa+j] = r[d] >> (8*j) & 255
                return
            n = LOAD[op]
            self.loads.update(range(pa, pa+n))
            v = sum(self.mem[pa+j] << (8*j) for j in range(n))
            if not op.endswith("u"):
                v = signed(v, 8*n)
        elif op in BRANCH:
            x, y = r[d], r[args[1]]
            if op in ("bge", "blt"):
                x, y = signed(x), signed(y)
            if {"beq": x == y, "bne": x != y, "bge": x >= y, "blt": x < y,
                "bgeu": x >= y, "bltu": x < y}[op]:
                self.pc = args[2]
            return
        elif op in ("jal", "jalr"):
            v = self.pc
            self.pc = args[1] if op == "jal" else (r[args[2]] + args[1]) & (MASK-1)
        elif op in ("lui", "auipc"):
            v = signed(args[1] << 12, 32) + (pc if op == "auipc" else 0)
        elif op == "fence":
            return
        else:
            x = r[args[1]]
            w = op.endswith("w")
            alu = op[:-1] if w else op
            imm = alu.endswith("i") or alu == "sltiu"
            y = args[2] if imm else r[args[2]]
            shift = y % (32 if w else 64)
            alu = alu[:-1] if alu.endswith("i") else alu
            if alu == "add":
                v = x + y
            elif alu == "mulhu":
                v = (x * y) >> 64
            elif alu == "mul":
                v = x * y
            elif alu == "sub":
                v = x - y
            elif alu == "and":
                v = x & y
            elif alu == "or":
                v = x | y
            elif alu == "xor":
                v = x ^ y
            elif alu == "sll":
                v = x << shift
            elif alu == "srl":
                v = (x & (0xFFFFFFFF if w else MASK)) >> shift
            elif alu == "sra":
                v = signed(x, 32 if w else 64) >> shift
            elif alu in ("sltu", "sltiu"):
                v = int(x < (y & MASK))
            else:
                raise ValueError(f"unsupported {op} at {pc:#x}")
            if w:
                v = signed(v, 32)
        if d:
            r[d] = v & MASK

    def trace(self, end: int, limit: int) -> list[Insn]:
        while self.pc != end:
            if len(self.rows) >= limit:
                raise ValueError(f"trace exceeded {limit} instructions at {self.pc:#x}")
            self.step()
        return self.rows



def blocks(rows: list[Insn]) -> tuple[list[list[Insn]], list[int]]:
    """Split at every observed control-flow edge, then intern basic blocks."""
    leaders = {rows[0].pc}
    for x, y in zip(rows, rows[1:]):
        if x.name in BRANCH or x.name in {"jalr", "jal"} or x.pc + x.width != y.pc:
            leaders.add(y.pc)
    starts = [i for i, x in enumerate(rows) if x.pc in leaders] + [len(rows)]
    table: list[list[Insn]] = []
    schedule: list[int] = []
    ids: dict[tuple[Insn, ...], int] = {}
    for lo, hi in zip(starts, starts[1:]):
        block = tuple(rows[lo:hi])
        if block not in ids:
            ids[block] = len(table)
            table.append(list(block))
        schedule.append(ids[block])
    return table, schedule


def render_table(rows: list[Insn], name: str, namespace: str = "M0.Early") -> str:
    table, _ = blocks(rows)
    return render_blocks(table, name, namespace)


def render_blocks(table: list[list[Insn]], name: str, namespace: str) -> str:
    out = [
        "import M0.EarlySchedule",
        "",
        "/-! Decoded basic blocks from the linked M0 ELF.",
        "Generated by tools/m0_rust_trace.py. Each row is checked by Lean. -/",
        "",
        f"namespace {namespace}.{name}",
        "",
        "open MachCSL LeanRV64D M0.Bare" + ("" if namespace == "M0.Early" else " M0.Early"),
        "",
        "set_option maxHeartbeats 2000000",
        "set_option maxRecDepth 8192",
        "",
    ]
    for i, block in enumerate(table):
        out.append(f"def b{i} : List Site :=")
        out.append("  [" + ",\n   ".join(x.lean() for x in block) + "]\n")
    out.append("def all : Blocks :=")
    body = [f"b{i}" for i in range(len(table))]
    out.append("  [" + ",\n   ".join(", ".join(body[k:k+12]) for k in range(0, len(body), 12)) + "]")
    out.extend(["", f"end {namespace}.{name}", ""])
    return "\n".join(out)


def render_schedule(rows: list[Insn], name: str) -> str:
    _, schedule = blocks(rows)
    return render_indices(schedule, name)


def render_indices(schedule: list[int], name: str) -> str:
    chunks = [", ".join(map(str, schedule[k:k+20])) for k in range(0, len(schedule), 20)]
    return f"def {name} : List Nat :=\n  [" + ",\n   ".join(chunks) + "]\n"



def render_sample(name: str, machine: Candidate, base: int, limit: int, relative: int | None = None) -> str:
    """An input mask is no stronger than the actual set of bytes observed."""
    used = {x for x in machine.loads if base <= x < limit}
    if not used:
        return f"def {name} : Sample := ⟨0, 0, 0, 0⟩\n"
    first, past = min(used), max(used) + 1
    mask = sum(1 << (x - first) for x in used)
    data = sum(machine.mem[x] << (8 * (x - first)) for x in used)
    return (f"def {name} : Sample :=\n"
            f"  ⟨{first-(base if relative is None else relative):#x}, {past-first:#x},\n"
            f"   {mask:#x},\n"
            f"   {data:#x}⟩\n")


def render_route(machine: Candidate) -> str:
    enter = next(i for i, x in enumerate(machine.rows) if x.pc == KERNEL + 0x802729B0)
    linked = machine.rows[:enter]
    chosen = machine.rows[enter:]
    call = "def callSites : List Site :=\n  [" + ",\n   ".join(x.lean() for x in linked) + "]\n"
    return "\n".join([
        "import M0.EarlyObserve",
        "import M0.EarlySites",
        "",
        "/-! Candidate schedule and input projections generated by tools/m0_rust_trace.py.",
        "The complete trace is rechecked in M0.EarlyChosen. -/",
        "",
        "namespace M0.Early",
        "",
        "open MachCSL LeanRV64D M0.Bare",
        "",
        "set_option maxRecDepth 65536",
        "set_option maxHeartbeats 2000000",
        "",
        call,
        render_schedule(chosen, "route"),
        render_sample("roTable", machine, 0x80278B10, 0x80280000),
        render_sample("roName", machine, 0x80280000, 0x802835FB, 0x80278B10),
        render_sample("dtStruct", machine, DTB + 40, DTB + 0xF00),
        render_sample("dtStrings", machine, DTB + 0xF00, DTB + 0x10F6, DTB + 40),
        "end M0.Early",
        "",
    ])


def render_args(machine: Candidate, first: int, limit: int) -> dict[str, str]:
    """Replay the next two calls, reusing the chosen-node basic blocks."""
    old, _ = blocks(machine.rows[first:])
    ids = {tuple(block): i for i, block in enumerate(old)}
    machine.rows = []
    machine.loads.clear()
    machine.stores.clear()
    args, schedule = blocks(machine.trace(KERNEL + 0x80258C8A, limit))
    new = [block for block in args if tuple(block) not in ids]
    ids.update((tuple(block), len(old) + i) for i, block in enumerate(new))
    route = [ids[tuple(args[i])] for i in schedule]
    return {
        "ArgsSites.lean": render_blocks(new, "Extra", "M0.Args"),
        "ArgsSchedule.lean": "\n".join([
            "import M0.ArgsSites",
            "import M0.EarlyObserve",
            "import M0.EarlySites",
            "",
            "/-! Additional inputs and block indices for the bootargs and initramfs calls.",
            "Generated by tools/m0_rust_trace.py. Old and new sites share one table. -/",
            "",
            "namespace M0.Args",
            "",
            "open M0.Early",
            "",
            "set_option maxRecDepth 65536",
            "set_option maxHeartbeats 2000000",
            "",
            render_indices(route, "indices"),
            render_sample("argTable", machine, 0x80278B10, 0x8027A000),
            render_sample("argName", machine, 0x8027A000, 0x802835FB, 0x80278B10),
            render_sample("argStruct", machine, DTB + 40, DTB + 0xF00),
            render_sample("argStrings", machine, DTB + 0xF00, DTB + 0x10F6, DTB + 40),
            "end M0.Args",
            "",
        ]),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, default=Path(".lake/m0/m0.elf"))
    parser.add_argument("--dtb", type=Path, default=Path(".lake/m0/virt.dtb"))
    parser.add_argument("--objdump", type=Path)
    parser.add_argument("--end", type=lambda x: int(x, 0), default=0xFFFFFFFF80258C5C)
    parser.add_argument("--limit", type=int, default=100000)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--lean", action="store_true", help="print every candidate row")
    output.add_argument("--emit", action="store_true", help="regenerate EarlySites and EarlyRoute")
    output.add_argument("--check", action="store_true", help="compare the checked-in candidates")
    parser.add_argument("--args", action="store_true",
                        help="include the bootargs and initramfs candidates in --emit or --check")
    parser.add_argument("--output", type=Path, default=Path("M0"))
    args = parser.parse_args()
    if args.args and not (args.emit or args.check):
        parser.error("--args requires --emit or --check")
    machine = Candidate(args.elf, args.dtb, args.objdump or objdump())
    rows = machine.trace(args.end, args.limit)
    if args.emit or args.check:
        if args.end != KERNEL + 0x80258C5C:
            parser.error("--emit and --check require the chosen return as their endpoint")
        first = next(i for i, x in enumerate(rows) if x.pc == KERNEL + 0x802729B0)
        files = {
            "EarlySites.lean": render_table(rows[first:], "Sites"),
            "EarlyRoute.lean": render_route(machine),
        }
        if args.args:
            files.update(render_args(machine, first, args.limit))
        for filename, body in files.items():
            path = args.output / filename
            if args.check:
                if path.read_text(encoding="utf-8") != body:
                    raise SystemExit(f"Candidate mismatch in {path}")
                print(f"Checked {path}")
            else:
                path.write_text(body, encoding="utf-8", newline="\n")
                print(f"Generated {path}")
    elif args.lean:
        print("[ " + ",\n  ".join(line.lean() for line in rows) + " ]")
    else:
        print(f"{len(rows)} steps, {len(set(rows))} distinct instructions")
        print(Counter(line.name for line in rows))


if __name__ == "__main__":
    main()
