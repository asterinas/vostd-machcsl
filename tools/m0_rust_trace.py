"""Produce candidate Lean block schedules for the linked RISC-V early boot parser.

This is a convenience for extracting a trace. The Lean checker re-decodes
every fetched word with Sail, checks it against the ELF, and verifies the
branch targets, execution, and memory conditions with MachCSL. No Python
calculation is a proof premise.
"""

from __future__ import annotations

import argparse
import copy
import re
import shutil
import struct
import subprocess
from collections import Counter
from dataclasses import dataclass
from itertools import accumulate
from pathlib import Path

MASK = 2**64 - 1
KERNEL = 0xFFFFFFFF00000000
LINEAR = 0xFFFF800000000000
DEFAULT_DTB = 0x87E00000
# Use the exact same anchors as the offline Lean code. The final proof
# checks each of them independently against the selected ELF.
IMAGE = Path(__file__).resolve().parents[1] / "M0" / "Code" / "Image.lean"


def linked_symbols(path: Path) -> dict[str, int]:
    """Read literal addresses emitted by m0_snapshot.lean in one namespace."""
    return {name: int(value, 16) for name, value in re.findall(
        r"^def (\w+) : BitVec 64 := (0x[0-9a-f]+)$", path.read_text(encoding="utf-8"), re.M)}


BOOT_KA = linked_symbols(IMAGE)
INIT_KA = linked_symbols(IMAGE.with_name("InitImage.lean"))
KA = BOOT_KA | INIT_KA


def instruction_offsets(path: Path) -> dict[str, tuple[int, ...]]:
    """Use the same compressed instruction boundaries as rv_pc% in Lean."""
    return {name: tuple(accumulate(map(int, widths), initial=0)) for name, widths in re.findall(
        r'^def (\w+)\.widths : String := "([24]+)"$', path.read_text(encoding="utf-8"), re.M)}


OFFSETS = instruction_offsets(IMAGE) | instruction_offsets(IMAGE.with_name("InitImage.lean"))


def site(symbol: str, index: int) -> int:
    return KA[symbol] + OFFSETS[symbol][index]


def lean_pc(symbol: str, index: int) -> str:
    return f"rv_pc% {symbol} [{index}]" if index else symbol


def block_id(symbol: str, index: int) -> str:
    """A proof reference is independent of global addresses and trace enumeration."""
    return f"{symbol}_at{index}"


START = site("infoSlow", 49)
CHOSEN_RETURN = site("infoSlow", 67)
ARGS_RETURN = site("infoSlow", 81)
RO = KA["roStart"] - KERNEL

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
    d, k = a[0], a[1] if len(a) > 1 else 0
    if op in ("li", "addi", "addiw", "lui", "slli"):
        if op == "li":
            op, a = "addi", (d, 0, k)
        elif op != "lui":
            a = (d, d, k)
    elif op == "addi16sp":
        op, a = "addi", (2, 2, k)
    elif op == "addi4spn":
        op = "addi"
    elif op in ("andi", "srli", "srai"):
        a = (d, d, k)
    elif op in ("mv", "add"):
        op, a = "add", (d, 0 if op == "mv" else d, k)
    elif op in ("or", "and", "sub", "xor", "addw", "subw"):
        a = (d, d, k)
    elif op in ("beqz", "bnez"):
        op, a = op[:-1], (d, 0, k)
    elif op in ("jr", "jalr"):
        op, a = "jalr", (int(op == "jalr"), 0, d)
    elif op == "j":
        op, a = "jal", (0, d)
    elif op in ("ld", "lw", "sd", "sw", "ldsp", "lwsp", "sdsp", "swsp"):
        if op.endswith("sp"):
            op = op[:-2]
    else:
        raise ValueError(f"unsupported compressed instruction {op} at {pc:#x}")
    return Insn(pc, 2, w, op, a)


class Candidate:
    def __init__(self, elf: Path, dtb: Path, exe: Path, dtb_address: int = DEFAULT_DTB):
        data = elf.read_bytes()
        self.mem: dict[int, int] = {}
        # Use the section at the checked read-only anchor. Its length is
        # independent of the address of the following unwind table.
        shoff = struct.unpack_from("<Q", data, 40)[0]
        shsize, shnum = struct.unpack_from("<HH", data, 58)
        sections = (struct.unpack_from("<QQQ", data, shoff + i * shsize + 16)
                    for i in range(shnum))
        ro_sizes = [size for va, _, size in sections if va == KA["roStart"] and size]
        if len(ro_sizes) != 1:
            raise ValueError("expected a unique nonempty section at roStart")
        self.ro_end = RO + ro_sizes[0]
        phoff = struct.unpack_from("<Q", data, 32)[0]
        for idx in range(struct.unpack_from("<H", data, 56)[0]):
            kind, _, off, _, pa, sz, memsz, _ = struct.unpack_from("<IIQQQQQQ", data, phoff + 56*idx)
            if kind == 1:
                self.mem.update(enumerate(data[off:off+sz].ljust(memsz, b"\0"), pa))
        self.dtb = dtb_address
        tree = dtb.read_bytes()
        header = struct.unpack_from(">10I", tree)
        if header[1] != len(tree):
            raise ValueError("DTB header size differs from file length")
        self.dtb_size = len(tree)
        self.strings = header[3]
        self.mem.update(enumerate(tree, self.dtb))
        self.mem.update(enumerate(struct.pack("<QQ10I", LINEAR + self.dtb, header[1], *header), KA['deviceTree'] - KERNEL))
        # The Bare prefix writes __kernel_loaded_offset before enabling
        # paging. Later code subtracts this value from the kernel VA.
        offset = KA["kernelBase"] - KA["_start"]
        self.mem.update(enumerate(struct.pack("<Q", offset), KA["loadedOffset"] - KERNEL))
        self.mem[KA['deviceTree'] - KERNEL + 0x38] = 2
        self.mem[KA['earlyInfo'] - KERNEL + 0x3070] = 1
        output = subprocess.check_output(
            [str(exe), "-d", "-j", ".text", "-M", "no-aliases", str(elf)], text=True)
        self.dis = {int(pc, 16): (op, args.split(" <")[0]) for pc, op, args in
                    re.findall(r"^([a-f0-9]{16}):\s+[a-f0-9]+\s+(\S+)[ \t]+([^\n]*)", output, re.M)}
        self.regs = [0] * 32
        self.regs[2] = KERNEL + KA['stackTop'] - 0x3190
        self.regs[8] = KA['earlyInfo']
        self.regs[9] = KA['earlyInfo'] + 0x3070
        self.regs[11] = self.dtb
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


def render_span(block: list[Insn]) -> str:
    if any(x.pc + x.width != y.pc for x, y in zip(block, block[1:])):
        raise ValueError("non-contiguous candidate block")
    start, stop = block[0].pc, block[-1].pc + block[-1].width
    base, name = max((addr, name) for name, addr in KA.items() if addr <= start)
    if any(start < addr < stop for addr in KA.values()):
        raise ValueError(f"split candidate block crossing a symbol at {start:#x}")

    def relative(pc: int) -> str:
        return lean_pc(f"KA.{name}", OFFSETS[name].index(pc - base))

    snapshot = "initSnapshot" if name in INIT_KA or (
        name == "memchrAligned" and stop > site("memchrAligned", 57)) else "snapshot"
    return f"rv_sites% KA.{snapshot} [{relative(start)}, {relative(stop)}]"


def render_table(rows: list[Insn], name: str, namespace: str = "M0.Early") -> str:
    table, _ = blocks(rows)
    return render_blocks(table, name, namespace)


def render_blocks(table: list[list[Insn]], name: str, namespace: str) -> str:
    out = [
        "import M0.Runtime.Early.EarlySchedule",
        "",
        "/-! Candidate block boundaries. Lean obtains the operands from Sail.",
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
    body = []
    for block in table:
        pc = block[0].pc
        owner = max((k for k in OFFSETS if KA[k] <= pc), key=KA.get)
        label = block_id(owner, OFFSETS[owner].index(pc - KA[owner]))
        if label in body:
            raise ValueError(f"conflicting intervals for {label}")
        body.append(label)
        out.append(f"def {label} : List Site :=")
        out.append("  " + render_span(block) + "\n")
    out.append("def all : Blocks :=")
    out.append("  [" + ",\n   ".join(", ".join(body[k:k+4]) for k in range(0, len(body), 4)) + "]")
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


def ro_samples(machine: Candidate, first: str, second: str) -> str:
    """Keep two sparse projections, cutting at the largest unobserved gap.
    No assumptions about the address order of strings and lookup tables.
    """
    used = sorted(x for x in machine.loads if RO <= x < machine.ro_end)
    cut = max(zip(used, used[1:]), key=lambda ab: ab[1] - ab[0],
              default=(RO, machine.ro_end))[1]
    return (render_sample(first, machine, RO, cut) + "\n"
            + render_sample(second, machine, cut, machine.ro_end, RO))


def ro_size(machine: Candidate) -> str:
    return ("/-! Generated by tools/m0_rust_trace.py. The image proof checks the owned range. -/\n"
            "namespace M0.KA\n\n"
            f"def roSize : Nat := {machine.ro_end - RO:#x}\n\nend M0.KA\n")


def isa_names(machine: Candidate) -> str:
    """Follow each str pointer used by the ISA certificate, including
    strings pooled elsewhere by the linker. Lean checks the actual loads.
    """
    def read(va: int, n: int) -> int:
        return int.from_bytes(bytes(machine.mem[va - KERNEL + j] for j in range(n)), "little")

    # Same AUIPC/ADDI pair as FdtKeys.table.
    pc = site("extensionInit", 247)
    hi, lo = read(pc, 4), read(site("extensionInit", 248), 4)
    if hi & 0x7f != 0x17 or lo & 0x707f != 0x13 or (hi >> 7) & 31 != (lo >> 15) & 31:
        raise ValueError("unexpected ISA table address pair")
    table = pc + signed(hi & ~0xfff, 32) + signed(lo >> 20, 12)
    keys = {}
    # Each 32-byte entry starts with a string slice. The current proof
    # observes the prefix through svadu. Neither pool order nor contiguity
    # of the strings is significant.
    for slot in range(table, KERNEL + machine.ro_end - 31, 32):
        addr, length = read(slot, 8), read(slot + 8, 8)
        if not KA["roStart"] <= addr < addr + length <= KERNEL + machine.ro_end:
            raise ValueError(f"invalid ISA string slice at {slot:#x}")
        name = read(addr, length).to_bytes(length, "little").decode("ascii")
        if not re.fullmatch("[a-z][a-z0-9]*", name) or name in keys:
            raise ValueError(f"unexpected ISA extension name {name!r}")
        keys[name] = addr
        if name == "svadu":
            break
    else:
        raise ValueError("missing end of the ISA probe")
    defs = "".join(f"def {key} : BitVec 64 := {va:#x}\n" for key, va in keys.items())
    return ("/-! Generated by tools/m0_rust_trace.py. The ISA probes check the ELF reads. -/\n"
            "namespace M0.LinkedKeys.ISA\n\n" + defs + "\nend M0.LinkedKeys.ISA\n")


def render_route(machine: Candidate) -> str:
    enter = next(i for i, x in enumerate(machine.rows) if x.pc == KA["chosen"])
    linked = machine.rows[:enter]
    chosen = machine.rows[enter:]
    call = "def callSites : List Site :=\n  " + render_span(linked) + "\n"
    return "\n".join([
        "import M0.Runtime.Early.EarlyObserve",
        "import M0.Runtime.Early.EarlySites",
        "",
        "/-! Candidate schedule and input projections generated by tools/m0_rust_trace.py.",
        "The complete trace is rechecked in M0.Runtime.Early.EarlyChosen. -/",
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
        ro_samples(machine, "roTable", "roName"),
        render_sample("dtStruct", machine, machine.dtb + 40, machine.dtb + machine.strings),
        render_sample("dtStrings", machine, machine.dtb + machine.strings, machine.dtb + machine.dtb_size, machine.dtb + 40),
        "end M0.Early",
        "",
    ])


def render_args(machine: Candidate, first: int, limit: int, regions: bool) -> dict[str, str]:
    """Replay the next two calls, reusing the chosen-node basic blocks."""
    old, _ = blocks(machine.rows[first:])
    ids = {tuple(block): i for i, block in enumerate(old)}
    machine.rows = []
    machine.loads.clear()
    machine.stores.clear()
    args, schedule = blocks(machine.trace(ARGS_RETURN, limit))
    new = [block for block in args if tuple(block) not in ids]
    ids.update((tuple(block), len(old) + i) for i, block in enumerate(new))
    route = [ids[tuple(args[i])] for i in schedule]
    files = {
        "DeviceTree/Arguments/ArgsSites.lean": render_blocks(new, "Extra", "M0.Args"),
        "DeviceTree/Arguments/ArgsSchedule.lean": "\n".join([
            "import M0.DeviceTree.Arguments.ArgsSites",
            "import M0.Runtime.Early.EarlyObserve",
            "import M0.Runtime.Early.EarlySites",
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
            ro_samples(machine, "argTable", "argName"),
            render_sample("argStruct", machine, machine.dtb + 40, machine.dtb + machine.strings),
            render_sample("argStrings", machine, machine.dtb + machine.strings, machine.dtb + machine.dtb_size, machine.dtb + 40),
            "end M0.Args",
            "",
        ]),
    }

    if regions:
        files.update(render_regions(machine, ids, limit))
    return files


def render_regions(machine: Candidate, ids: dict[tuple[Insn, ...], int], limit: int) -> dict[str, str]:
    """Resume after the record loop and memcpy, both proved by induction."""
    machine.trace(site("parse_memory_regions", 41), limit)
    machine.rows = []
    machine.loads.clear()
    machine.stores.clear()
    table, schedule = blocks(machine.trace(site("parse_memory_regions", 65), limit))
    new = [b for b in table if tuple(b) not in ids]
    offset = len(ids)
    ids.update((tuple(block), offset + i) for i, block in enumerate(new))
    route = [ids[tuple(table[i])] for i in schedule]
    files = {
        "Memory/Regions/Sites.lean": render_blocks(new, "Extra", "M0.Regions.Search"),
        "Memory/Regions/Schedule.lean": "\n".join([
            "import M0.Memory.Regions.Sites",
            "import M0.Runtime.Early.EarlyObserve",
            "",
            "/-! Candidate route through Fdt::memory and Memory::regions.",
            "Generated by tools/m0_rust_trace.py. -/",
            "",
            "namespace M0.Regions.Search",
            "",
            "open M0.Early",
            "",
            "set_option maxRecDepth 65536",
            "",
            render_indices(route, "indices"),
            ro_samples(machine, "roTable", "roName"),
            render_sample("dtStruct", machine, machine.dtb + 40, machine.dtb + machine.strings),
            render_sample("dtStrings", machine, machine.dtb + machine.strings, machine.dtb + machine.dtb_size, machine.dtb + 40),
            "end M0.Regions.Search",
            "",
        ]),
    }

    files.update(render_dram(machine, limit))
    files.update(render_reserved(machine, ids, limit))
    files.update(render_collect(machine, ids, limit))
    files.update(render_normalize(machine, limit))
    files.update(render_allocator(copy.deepcopy(machine), limit))
    files.update(render_kernel(machine, ids, limit))
    return files


def render_dram(machine: Candidate, limit: int) -> dict[str, str]:
    """Read the memory tuple and the firmware reservation terminator."""
    machine.rows = []
    machine.loads.clear()
    machine.stores.clear()
    table, schedule = blocks(machine.trace(site("parse_memory_regions", 184), limit))
    return {
        "Memory/Regions/DramSites.lean": render_blocks(table, "Sites", "M0.Regions.Dram"),
        "Memory/Regions/DramSchedule.lean": "\n".join([
            "import M0.Memory.Regions.DramSites",
            "import M0.Runtime.Early.EarlyObserve",
            "",
            "/-! Generated by tools/m0_rust_trace.py from the selected DTB. -/",
            "namespace M0.Regions.Dram",
            "open M0.Early",
            "",
            render_indices(schedule, "indices"),
            render_sample("reservations", machine, machine.dtb + 40, machine.dtb + 0x38),
            render_sample("memoryReg", machine, machine.dtb + 0x38, machine.dtb + machine.dtb_size, machine.dtb + 40),
            "end M0.Regions.Dram",
            "",
        ]),
    }


def reg_access(x: Insn) -> tuple[set[int], set[int]]:
    """Read and written GPRs for proposing sparse intermediate states."""
    op, a = x.name, x.args
    if op in BRANCH:
        return set(a[:2]), set()
    if op in STORE:
        return {a[0], a[2]}, set()
    if op == "fence":
        return set(), set()
    if op in LOAD or op == "jalr":
        return {a[2]}, {a[0]}
    if op in ("jal", "lui", "auipc"):
        return set(), {a[0]}
    alu = op.removesuffix("w")
    return ({a[1]} if alu.endswith("i") or alu == "sltiu" else set(a[1:])), {a[0]}


def anchor(machine: Candidate, value: int, fdt_base: int) -> str:
    """Names for pointers in the candidate register projections."""
    offset = value - (LINEAR + machine.dtb)
    if 0 <= offset < machine.dtb_size:
        return f"(Rust.dtbVA + {offset:#x})" if offset else "Rust.dtbVA"
    stack = KERNEL + KA["stackTop"]
    if stack - 0x10000 <= value <= stack:
        return f"(KA.sp - {stack - value:#x})"
    if value == fdt_base:
        return "fdtAnchor"
    if KA["kernelBase"] <= value <= KA["bssEnd"]:
        # Reserved.Data imports the boot image alone. A nearby symbol
        # from InitImage may be absent from its environment after a relink.
        pc, key = max((a, k) for k, a in BOOT_KA.items() if a <= value)
        if pc != value and value - pc in OFFSETS.get(key, ()):
            return "(" + lean_pc(f"KA.{key}", OFFSETS[key].index(value - pc)) + ")"
        return f"(KA.{key} + {value - pc:#x})" if pc != value else f"KA.{key}"
    return f"{value:#x}"


def intern_route(rows: list[Insn], ids: dict[tuple[Insn, ...], int]) -> tuple[list[list[Insn]], list[int]]:
    """Keep earlier block boundaries even when this traversal skips a branch."""
    table, route = blocks(rows)
    first = {block[0]: block for block in ids}
    fresh = []
    schedule = []
    for idx in route:
        remaining = tuple(table[idx])
        while remaining:
            old = first.get(remaining[0])
            if old is None:
                n = next((i for i, x in enumerate(remaining) if x in first), len(remaining))
                old = remaining[:n]
                ids[old] = len(ids)
                first[old[0]] = old
                fresh.append(list(old))
            if remaining[:len(old)] != old:
                raise ValueError(f"partial reuse of a block at {remaining[0].pc:#x}")
            schedule.append(ids[old])
            remaining = remaining[len(old):]
    return fresh, schedule


def render_reserved(machine: Candidate, ids: dict[tuple[Insn, ...], int], limit: int) -> dict[str, str]:
    """Propose checkpoints at instruction boundaries of the reserved-memory lookup.

    Liveness only controls certificate size. Every transition must succeed
    in Lean even if all the registers and bytes omitted here are arbitrary.
    """
    def clone() -> Candidate:
        other = copy.copy(machine)
        other.regs = machine.regs.copy()
        other.mem = machine.mem.copy()
        other.loads, other.stores, other.rows = set(), set(), []
        return other

    # s5 holds the merged-global base on entry. Lean obtains its value
    # independently from the two decoded instructions in Regions.Frame.
    fdt_base = machine.regs[21]
    if not KA["kernelBase"] <= fdt_base < KA["bssEnd"]:
        raise ValueError("unexpected global base at the reserved-memory lookup")
    replay, restart = clone(), clone()
    machine.rows = []
    machine.loads.clear()
    machine.stores.clear()
    machine.trace(site("parse_memory_regions", 193), limit)
    fresh, route = intern_route(machine.rows, ids)
    blocks_by_id = list(ids)
    deep = KA["stackTop"] - 0x10000
    low_end = KA["stackTop"] - 0x9300
    # Recover the intermediate registers and values from a separate replay.
    live_regs = {2, 8, 9, 16, *range(18, 28)}
    live_mem: set[int] = set()
    bounds = [0]
    for i in route:
        bounds.append(bounds[-1] + len(blocks_by_id[i]))
    loads = []
    for row in machine.rows:
        if row.name in STORE or row.name in LOAD:
            a = (replay.regs[row.args[2]] + row.args[1]) & MASK
            pa = a - (KERNEL if a >= KERNEL else LINEAR)
            width = (STORE if row.name in STORE else LOAD)[row.name]
            loads.append(set(range(pa, pa + width)) if deep <= pa < low_end else set())
        else:
            loads.append(None)
        replay.step()
    live = {len(route): (live_regs.copy(), live_mem.copy())}
    for j in reversed(range(len(route))):
        for i in reversed(range(bounds[j], bounds[j+1])):
            x = machine.rows[i]
            reads, writes = reg_access(x)
            live_regs = (live_regs - writes | reads) - {0}
            if loads[i]:
                if x.name in STORE:
                    live_mem -= loads[i]
                else:
                    live_mem |= loads[i]
        if j == 0 or machine.rows[bounds[j]].pc in (KA["nodeFind"], KA["skipNode"]):
            live[j] = (live_regs.copy(), live_mem.copy())
    cuts = [0]
    while bounds[-1] - bounds[cuts[-1]] > 14500:
        pos = bounds[cuts[-1]]
        choices = [j for j in live if pos + 8000 <= bounds[j] <= pos + 14500]
        cuts.append(min(choices, key=lambda j: (len(live[j][1]), -bounds[j])))
    cuts.append(len(route))
    if live[0][1]:
        raise ValueError("unexpected stack input to reserved-memory search")
    text = [
        "import M0.Memory.Regions.Reserved.Sites",
        "import M0.Memory.Regions.Reserved.Spec",
        "",
        "/-! Candidate live values and basic-block indices for each checkpoint.",
        "Generated by tools/m0_rust_trace.py. -/",
        "namespace M0.Regions.Reserved",
        "open M0.Early",
        "",
        "set_option maxRecDepth 65536",
        "set_option maxHeartbeats 4000000",
        "",
        ro_samples(machine, "roTable", "roNames"),
        render_sample("dtStruct", machine, machine.dtb + 40, machine.dtb + machine.strings),
        render_sample("dtStrings", machine, machine.dtb + machine.strings, machine.dtb + machine.dtb_size, machine.dtb + 40),
    ]
    replay = restart
    for i, j in enumerate(cuts):
        start = bounds[j]
        while len(replay.rows) < start:
            replay.step()
        regs, mem = live[j]
        replay.loads = mem
        text.append(render_sample(f"stack{i}", replay, deep, low_end))
        result_word = range(low_end + 0x3058, low_end + 0x3060)
        empty = all(a in replay.stores and replay.mem[a] == 0 for a in result_word)
        reg_text = [f"({r}, {anchor(machine, replay.regs[r], fdt_base)})" for r in sorted(regs)]
        text.extend([f"def cut{i} : Point where", f"  pc := {anchor(machine, replay.pc, fdt_base)}",
                     f"  stack := stack{i}",
                     "  regs := [" + ",\n           ".join(", ".join(reg_text[k:k+3])
                         for k in range(0, len(reg_text), 3)) + "]",
                     f"  emptySlot := {str(empty).lower()}", ""])
        if i < len(cuts)-1:
            text.append(render_indices(route[j:cuts[i+1]], f"route{i}"))
    text.extend(["end M0.Regions.Reserved", ""])
    return {"Memory/Regions/Reserved/Sites.lean": render_blocks(fresh, "Sites", "M0.Regions.Reserved"),
            "Memory/Regions/Reserved/Data.lean": "\n".join(text)}


def render_collect(machine: Candidate, ids: dict[tuple[Insn, ...], int], limit: int) -> dict[str, str]:
    """Trace the construction of the kernel and DTB reservations."""
    machine.rows = []
    machine.loads.clear()
    machine.stores.clear()
    machine.trace(KA["normalizeRegions"], limit)
    fresh, route = intern_route(machine.rows, ids)
    return {
        "Memory/Regions/Collect/Sites.lean": render_blocks(fresh, "Sites", "M0.Regions.Collect"),
        "Memory/Regions/Collect/Data.lean": "\n".join([
            "import M0.Memory.Regions.Collect.Sites",
            "import M0.Runtime.Early.EarlyObserve",
            "",
            "/-! Generated by tools/m0_rust_trace.py from the selected DTB. -/",
            "namespace M0.Regions.Collect",
            "open M0.Early",
            "set_option maxRecDepth 65536",
            "",
            render_indices(route, "indices"),
            ro_samples(machine, "roTable", "roNames"),
            render_sample("dtStruct", machine, machine.dtb + 40, machine.dtb + machine.strings),
            render_sample("dtStrings", machine, machine.dtb + machine.strings, machine.dtb + machine.dtb_size, machine.dtb + 40),
            "end M0.Regions.Collect",
            "",
        ]),
    }


def render_normalize(machine: Candidate, limit: int) -> dict[str, str]:
    """Only the sorting passes need schedules. The loops and both aligned
    copies between/after them use the parametric WP proofs directly."""
    files = {}
    base = KA["normalizeRegions"]
    for name, start, stop in (("Align", base, site("normalizeRegions", 114)),
                              ("Merge", site("normalizeRegions", 128), KA["memcpy"])):
        machine.rows = []
        machine.trace(start, limit)
        machine.rows = []
        machine.trace(stop, limit)
        table, route = blocks(machine.rows)
        sites = render_blocks(table, name, "M0.Regions.Normalize")
        files[f"Memory/Regions/Normalize/{name}Sites.lean"] = sites.replace(
            "end M0.Regions.Normalize.", render_indices(route, "indices") +
            "\nend M0.Regions.Normalize.")
    return files


def render_allocator(machine: Candidate, limit: int) -> dict[str, str]:
    """Get the published record bytes from the two checked copies. The
    AMOOR is proved separately in Lean with the original zero BSS word."""
    machine.rows = []
    machine.trace(site("infoSlow", 121), limit)
    machine.mem[KA["earlyInfo"] - KERNEL + 0x3070] = 2
    machine.pc = site("ostdInit", 6)
    machine.regs = [0] * 32
    machine.regs[2] = KERNEL + KA["stackTop"] - 0xb0
    machine.rows = []
    machine.trace(site("allocatorInit", 9), limit)
    machine.pc += 4
    machine.regs[11] = 0
    machine.mem[KA["allocator"] - KERNEL] = 1
    machine.rows = []
    machine.trace(site("ostdInit", 8), limit)
    table, route = blocks(machine.rows)
    ns = "M0.Allocator"
    sites = render_blocks(table, "Sites", ns).replace(
        "import M0.Runtime.Early.EarlySchedule", "import M0.Runtime.Early.EarlySchedule\nimport M0.Code.InitImage")
    sites = sites.replace("end M0.Allocator.", render_indices(route, "indices") +
                          "\nend M0.Allocator.")
    return {"Memory/Allocator/Sites.lean": sites}


def render_kernel(machine: Candidate, ids: dict[tuple[Insn, ...], int], limit: int) -> dict[str, str]:
    """The three preceding calls and prologues are proved independently.
    Only the stack pointer is needed at this cut. The Lean execution
    certificate must work for arbitrary values of the other registers."""
    files = {}
    machine.pc = site("extensionInit", 14)
    machine.regs = [0] * 32
    machine.regs[2] = KERNEL + KA["stackTop"] - 0x390
    for name, stop in (("Cpus", site("extensionInit", 30)),
                       ("Isa", site("isaSlow", 5)),
                       ("Processors", site("ostdInit", 32))):
        if name == "Processors":
            # The return from set_logger has its own path proof. Only SP and
            # the shared FDT/rodata are inputs to this read-only traversal.
            machine.pc = site("ostdInit", 30)
            machine.regs = [0] * 32
            machine.regs[2] = KERNEL + KA["stackTop"] - 0xb0
        machine.rows = []
        machine.loads.clear()
        machine.stores.clear()
        machine.trace(stop, limit)
        fresh, indices = intern_route(machine.rows, ids)
        ns = f"M0.KernelInit.{name}"
        sites = render_blocks(fresh, "Sites", ns).replace(
            "import M0.Runtime.Early.EarlySchedule", "import M0.Runtime.Early.EarlySchedule\nimport M0.Code.InitImage")
        files[f"Runtime/Init/KernelInit/{name}Sites.lean"] = sites
        files[f"Runtime/Init/KernelInit/{name}Data.lean"] = "\n".join([
            f"import M0.Runtime.Init.KernelInit.{name}Sites",
            "import M0.Runtime.Early.EarlyObserve",
            "",
            "/-! Generated by tools/m0_rust_trace.py from the selected DTB. -/",
            f"namespace {ns}",
            "open M0.Early",
            "set_option maxRecDepth 65536",
            "",
            render_indices(indices, "indices"),
            ro_samples(machine, "roTable", "roNames"),
            render_sample("dtStruct", machine, machine.dtb + 40, machine.dtb + machine.strings),
            render_sample("dtStrings", machine, machine.dtb + machine.strings, machine.dtb + machine.dtb_size, machine.dtb + 40),
            f"end {ns}",
            "",
        ])
    return files


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elf", type=Path, default=Path(".lake/m0/m0.elf"))
    parser.add_argument("--dtb", type=Path, default=Path(".lake/m0/virt.dtb"))
    parser.add_argument("--dtb-address", type=lambda x: int(x, 0), default=DEFAULT_DTB)
    parser.add_argument("--objdump", type=Path)
    parser.add_argument("--end", type=lambda x: int(x, 0), default=CHOSEN_RETURN)
    parser.add_argument("--limit", type=int, default=300000)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--lean", action="store_true", help="print candidate basic block ranges")
    output.add_argument("--emit", action="store_true", help="regenerate EarlySites and EarlyRoute")
    output.add_argument("--check", action="store_true", help="compare the checked-in candidates")
    parser.add_argument("--args", action="store_true",
                        help="include the bootargs and initramfs candidates in --emit or --check")
    parser.add_argument("--regions", action="store_true",
                        help="also include bootargs, memory regions and kernel initialization")
    parser.add_argument("--output", type=Path, default=Path("M0"))
    args = parser.parse_args()
    if args.regions:
        args.args = True
    if args.args and not (args.emit or args.check):
        parser.error("--args requires --emit or --check")
    machine = Candidate(args.elf, args.dtb, args.objdump or objdump(), args.dtb_address)
    rows = machine.trace(args.end, args.limit)
    if args.emit or args.check:
        if args.end != CHOSEN_RETURN:
            parser.error("--emit and --check require the chosen return as their endpoint")
        first = next(i for i, x in enumerate(rows) if x.pc == KA["chosen"])
        files = {
            "Code/Rodata.lean": ro_size(machine),
            "Runtime/Early/EarlySites.lean": render_table(rows[first:], "Sites"),
            "Runtime/Early/EarlyRoute.lean": render_route(machine),
        }
        if args.args:
            files.update(render_args(machine, first, args.limit, args.regions))
        if args.regions:
            files["Code/IsaNames.lean"] = isa_names(machine)
        for filename, body in files.items():
            path = args.output / filename
            if args.check:
                if path.read_text(encoding="utf-8") != body:
                    raise SystemExit(f"Candidate mismatch in {path}")
                print(f"Checked {path}")
            elif path.is_file() and path.read_text(encoding="utf-8") == body:
                print(f"Unchanged {path}")
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(body, encoding="utf-8", newline="\n")
                print(f"Generated {path}")
    elif args.lean:
        print(render_table(rows, "Sites"))
    else:
        print(f"{len(rows)} steps, {len(set(rows))} distinct instructions")
        print(Counter(line.name for line in rows))


if __name__ == "__main__":
    main()
