"""Regenerate the PC-indexed Lean table for startup after find_node entry.

Usage from the repository root:
    python tools/m0_boot_trace.py --check --report
    python tools/m0_boot_trace.py --write

The four inputs and a synthetic variant are described in docs/m0.md. The
additional allocator and FDT parser blocks are checked against the ELF
independently of the example runs.
All traces are proposals. The generated files contain only instruction boundaries,
additional fetch windows and a lookup tree. Lean checks instruction bytes,
operands, control flow and memory operations for the actual input.
"""

from __future__ import annotations

import argparse
import re
from bisect import bisect_left
from pathlib import Path

from m0_rust_trace import (
    Candidate, IMAGE, KA, KERNEL, LINEAR, MASK, OFFSETS, block_id, instruction_offsets,
    lean_pc, linked_symbols, objdump, signed, site,
)

ROOT = IMAGE.parents[2]
ARTIFACTS = ROOT / ".lake" / "m0"
FOLDER = ROOT / "M0" / "Code" / "Blocks"

# Keyed by the enabled hart count. The firmware selects the last hart.
INPUTS = {
    1: ("virt.dtb", 0x87e00000),
    2: ("virt-2-64.dtb", 0x83e00000),
    4: ("virt-4-128.dtb", 0x87e00000),
    8: ("virt-8-256.dtb", 0x8fe00000),
}
BLOCK_SYMBOLS = linked_symbols(FOLDER / "Bindings.lean")
SYMBOLS = KA | BLOCK_SYMBOLS
POSITIONS = OFFSETS | instruction_offsets(FOLDER / "Bindings.lean")
ANCHORS = {SYMBOLS[k]: k for k in POSITIONS}


def pc_at(name: str, index: int) -> int:
    return SYMBOLS[name] + POSITIONS[name][index]


# Half-open instruction ranges for paths not taken by the boot fixtures.
# This includes allocation failure, descriptor setup, one-cell memory,
# optional properties, UTF-8 strings and both ISA extension encodings.
SUPPLEMENTAL = {
    "allocatorInit": [
        (72, 73), (86, 87), (87, 88), (88, 97), (97, 102), (143, 146),
    ],
    "bootargs": [
        (37, 48), (48, 54), (77, 86), (86, 89), (89, 93), (93, 99),
    ],
    "cpuProperty": [
        (41, 52), (52, 58),
    ],
    "earlyAlloc": [
        (39, 42), (42, 46), (46, 47), (47, 48), (50, 55),
    ],
    "extensionInit": [
        (57, 63), (70, 72), (72, 75), (250, 256), (256, 257), (257, 259),
        (259, 261), (261, 265), (265, 268), (268, 270), (270, 271), (271, 276),
        (276, 279), (279, 281), (281, 289), (289, 292), (292, 294), (294, 299),
        (299, 301), (301, 308), (308, 311), (327, 328), (328, 329), (329, 332),
        (387, 389), (389, 390), (390, 393), (397, 412), (429, 433), (433, 438),
        (438, 447), (447, 451), (451, 454), (472, 474), (481, 483), (510, 511),
        (530, 531), (594, 604), (602, 604),
    ],
    "fdtChild": [
        (21, 30), (30, 32), (34, 36), (36, 39),
    ],
    "fdtU32": [
        (0, 3), (3, 21), (21, 23),
    ],
    "frameMeta": [
        (108, 111), (111, 116), (116, 120), (120, 122), (122, 123), (123, 129),
        (129, 138),
    ],
    "fromUtf8": [
        (69, 74), (74, 75), (75, 76), (76, 78), (78, 82), (83, 85),
        (85, 88), (88, 90), (90, 92), (93, 95), (95, 98), (98, 100),
        (100, 102), (103, 104), (106, 108), (109, 111), (112, 114), (114, 116),
        (116, 118), (118, 120), (120, 123), (128, 130), (130, 133), (133, 135),
        (135, 138), (138, 140),
    ],
    "initramfs": [
        (43, 54), (54, 56), (56, 64), (64, 66), (66, 77), (77, 79),
    ],
    "isaNext": [
        (51, 52),
    ],
    "memchrAligned": [
        (29, 41), (41, 43), (52, 54),
    ],
    "nodeFind": [
        (46, 59), (59, 64), (288, 299), (299, 306), (360, 363), (362, 363), (363, 376),
        (376, 379),
    ],
    "nodeString": [
        (9, 10), (25, 29), (29, 33), (33, 40), (40, 47), (47, 48),
        (48, 50), (50, 58), (58, 59), (59, 63),
    ],
    "nodeUsize": [
        (30, 79), (79, 81),
    ],
    "parse_memory_regions": [
        (79, 80), (80, 85), (85, 87), (87, 91), (113, 118), (118, 120),
        (120, 123),
    ],
    "processorCount": [
        (73, 76), (76, 78), (78, 81), (81, 82),
    ],
    "property": [
        (38, 49), (49, 52), (65, 70), (70, 72), (78, 90), (90, 97),
    ],
    "skipNode": [
        (143, 146), (145, 146), (146, 159), (159, 162),
    ],
    "splitNext": [
        (51, 52),
    ],
    "usableHarts": [
        (19, 21), (21, 28), (28, 29), (29, 33), (79, 84),
    ],
}
SUPPLEMENTAL_BLOCKS = {
    pc_at(k, start): pc_at(k, stop)
    for k, ranges in SUPPLEMENTAL.items() for start, stop in ranges
}

# The addresses denote entry and continuation, so the interval can
# contain skipped instructions (e.g. the SIE branch in logStatus).
SPECIAL = {
    "isa": (site("isaSlow", 5), site("isaSlow", 13)),
    "logger": (site("setLogger", 3), site("setLogger", 7)),
    "allocator": (site("allocatorInit", 9), site("allocatorInit", 10)),
    "earlyAlloc": (site("earlyAlloc", 5), site("earlyAlloc", 6)),
    "apOnce": (site("apOnce", 5), site("apOnce", 13)),
    "cpuStatus": (site("ostdInit", 40), site("ostdInit", 43)),
    "logStatus": (site("writeLog", 47), site("writeLog", 52)),
    "serial": (site("writeLog", 57), site("writeLog", 67)),
    "commandOnce": (site("cmdSlow", 11), site("cmdSlow", 19)),
}
CHECKPOINTS = {
    "find": KA["nodeFind"],
    "chosen": site("infoSlow", 67),
    "args": site("infoSlow", 81),
    "regions": KA["parse_memory_regions"],
    "iterator": site("parse_memory_regions", 65),
    "dram": site("parse_memory_regions", 184),
    "reserved": site("parse_memory_regions", 193),
    "collect": KA["normalizeRegions"],
    "normalize": site("infoSlow", 104),
    "publish": site("riscv_boot", 123),
    "cpus": site("extensionInit", 30),
    "isa": site("isaSlow", 5),
    "isaDone": site("ostdInit", 6),
    "allocator": site("ostdInit", 8),
    "logger": site("ostdInit", 30),
    "processorCount": site("ostdInit", 32),
    "bsp": site("ostdInit", 40),
    "cpuLocal": site("ostdInit", 50),
    "frameMeta": KA["frameMeta"],
    "format": KA["fmtWrite"],
}

# Snapshot names and complete little-endian fetch words, indexed by PC.
Windows = dict[int, tuple[str, int]]
Spans = list[tuple[int, int]]
Paths = dict[int, list[int]]


class Boot(Candidate):
    """Candidate for the non-interfering boot hart, with first-try SC success."""

    def __init__(self, elf: Path, dtb: Path, exe: Path, pa: int, hid: int, padding: int = 0):
        super().__init__(elf, dtb, exe, pa)
        top = KA["stackTop"]
        self.regs[3] = KA["cpuLocal"]
        self.store(top - 0xa0, KA["earlyInfo"])
        self.store(top - 0x98, site("infoOnce", 14))
        self.store(top - 0x88, site("riscv_boot", 123))
        self.store(top - 0x80, pa)
        self.store(KA["hartId"] - KERNEL, hid, 4)
        # The page-rounded CPU-local copy includes a short gap between
        # PT_LOAD segments. Pick a concrete byte for trace generation.
        for a in range(KA["cpuLocalEnd"] - KERNEL, KA["bssStart"] - KERNEL):
            self.mem.setdefault(a, padding)
        self.reservation = None
        self.trace(KA["nodeFind"], 100)
        self.rows.clear()
        self.loads.clear()
        self.stores.clear()

    def store(self, address: int, value: int, width: int = 8) -> None:
        self.mem.update(enumerate(value.to_bytes(width, "little"), address))

    def read(self, address: int, width: int) -> int:
        return sum(self.mem[address + j] << (8 * j) for j in range(width))

    def step(self) -> None:
        op = self.dis[self.pc][0]
        if not op.startswith(("lr.", "sc.", "amo", "csr")):
            super().step()
            return

        if not any(lo <= self.pc < hi for lo, hi in SPECIAL.values()):
            raise ValueError(f"unhandled special instruction at {self.pc:#x}")
        word = self.read(self.pc - KERNEL, 4)
        dest, base, src = (word >> 7) & 31, (word >> 15) & 31, (word >> 20) & 31
        if op == "csrrs" and word >> 20 == 0x100 and base == 0:
            # The following ANDI observes only SSTATUS.SIE, which is clear.
            result = 0
        else:
            v = self.regs[base]
            a = v - (KERNEL if v >= KERNEL else LINEAR)
            n = {2: 4, 3: 8}[(word >> 12) & 7]
            old = self.read(a, n)
            result = signed(old, 8 * n) & MASK
            src_value = self.regs[src] % (1 << (8 * n))
            if op in ("lr.w.aq", "lr.d.aq"):
                self.reservation = (a, n)
            elif op in ("sc.w", "sc.d"):
                if self.reservation != (a, n):
                    raise ValueError(f"unpaired SC at {self.pc:#x}")
                self.reservation = None
                self.store(a, src_value, n)
                result = 0
            elif op == "amoor.w.aq":
                self.store(a, old | src_value, n)
            else:
                raise ValueError(f"unsupported {op} at {self.pc:#x}")
        if dest:
            self.regs[dest] = result
        self.pc += 4


def capture(machine: Boot, stop: int = KA["fmtWrite"], limit: int = 4_000_000) -> list[int]:
    """Advance a fresh candidate, recording instruction PCs before each step."""
    path = []
    while machine.pc != stop:
        if len(path) >= limit:
            raise ValueError(f"trace exceeded {limit} instructions at {machine.pc:#x}")
        path.append(machine.pc)
        machine.step()
        machine.rows.clear()
    return path


def snapshots() -> Windows:
    windows = {}
    for path, name in ((IMAGE, "KA.snapshot"), (IMAGE.with_name("InitImage.lean"), "KA.initSnapshot")):
        text = path.read_text(encoding="utf-8")
        for a, n, w in re.findall(r"⟨(0x[\da-f]+), (\d+), (0x[\da-f]+)⟩", text):
            pc, size, bits = int(a, 16), int(n), int(w, 16)
            windows.update({pc + i: (name, bits >> (8 * i) & 0xffffffff) for i in range(size - 3)})
    return windows


def extra(pcs: set[int], windows: Windows, image: dict[int, int]) -> str:
    """Pack only the windows missing from the existing M0 snapshots."""
    spans = []
    for pc in sorted(pcs - windows.keys()):
        if spans and spans[-1][1] >= pc:
            spans[-1][1] = pc + 4
        else:
            spans.append([pc, pc + 4])
    rows = []
    for a, b in spans:
        bits = int.from_bytes(bytes(image[j - KERNEL] for j in range(a, b)), "little")
        rows.append(f"⟨{a:#x}, {b-a}, {bits:#x}⟩")
        windows.update({a + i: ("extraSnapshot", bits >> (8 * i) & 0xffffffff) for i in range(b-a-3)})
    return """import M0.Code.InitImage

/-! Supplementary fetch windows for multi-hart startup.
Generated by tools/m0_boot_trace.py. The ELF is checked separately. -/

namespace M0.Runtime.Blocks

def apOnceStart : BitVec 64 := KA.apOnce
def fillStart : BitVec 64 := KA.memset

def extraSnapshot : MachCSL.Binary.Snapshot :=
  [""" + ",\n   ".join(rows) + """]

end M0.Runtime.Blocks
"""


def location(pc: int) -> tuple[str, int]:
    """Reject gaps, data and the middle of a 32-bit instruction."""
    anchor = max(addr for addr in ANCHORS if addr <= pc)
    name = ANCHORS[anchor]
    index = POSITIONS[name].index(pc - anchor)
    if index == len(POSITIONS[name]) - 1:
        raise ValueError(f"no instruction at end of {name}")
    return name, index


def relative(name: str, pc: int) -> str:
    key = name if name in BLOCK_SYMBOLS else f"KA.{name}"
    return lean_pc(key, POSITIONS[name].index(pc - SYMBOLS[name]))


def width(w: int) -> int:
    return 4 if w & 3 == 3 else 2


def transfer(w: int) -> bool:
    if width(w) == 4:
        return w & 0x7f in {0x63, 0x67, 0x6f}
    # C.J, C.BEQZ, C.BNEZ or C.JR/C.JALR.
    return (w & 3 == 1 and w >> 13 & 7 in (5, 6, 7)
            or w & 3 == 2 and w >> 13 & 7 == 4 and w >> 2 & 31 == 0)


def partition(traces: Paths, windows: Windows) -> Spans:
    """Split the union after control transfers and before every observed target."""
    pcs = set.union(*map(set, traces.values()))
    fronts = set(ANCHORS) | set(CHECKPOINTS.values())
    for a, b in SPECIAL.values():
        fronts.update((a, b))
        pcs.difference_update(range(a, b, 2))
    for path in traces.values():
        for pc, q in zip(path, path[1:]):
            name, w = windows[pc]
            nxt = pc + width(w)
            if transfer(w) or nxt != q or name != windows[q][0]:
                fronts.update((q, nxt))
    spans = []
    for pc in sorted(pcs):
        if spans and pc not in fronts and spans[-1][1] == pc:
            pc0, _ = spans.pop()
        else:
            pc0 = pc
        spans.append((pc0, pc + width(windows[pc][1])))
    return spans


def supplemental_pcs(dis: dict[int, tuple[str, str]], image: dict[int, int]) -> set[int]:
    """Check instruction boundaries and reject any internal control transfer."""
    pcs = set()
    for start, stop in SUPPLEMENTAL_BLOCKS.items():
        pc = start
        while pc < stop:
            if pc not in dis:
                raise ValueError(f"no instruction at supplemental PC {pc:#x}")
            word = sum(image[pc - KERNEL + j] << (8 * j) for j in range(4))
            nxt = pc + width(word)
            if nxt > stop or (transfer(word) and nxt != stop):
                raise ValueError(f"invalid supplemental block end {stop:#x} at {pc:#x}")
            pcs.add(pc)
            pc = nxt
    return pcs


def render_part(spans: Spans, windows: Windows) -> str:
    lines = ["import M0.Runtime.Replay", "import M0.Runtime.Early.EarlyDecode", "import M0.Code.InitImage",
             "import M0.Code.Blocks.Extra", "",
             "/-! Candidate block boundaries generated by tools/m0_boot_trace.py.",
             "Lean decodes the bytes from the snapshots and validates each site. -/", "",
             "namespace M0.Runtime.Blocks", "",
             "set_option maxHeartbeats 2000000", "set_option maxRecDepth 8192", ""]
    needs_bindings = False
    for a, b in spans:
        name, index = location(a)
        needs_bindings |= name in BLOCK_SYMBOLS
        lo, hi = relative(name, a), relative(name, b)
        cache = windows[a][0]
        lines.extend([f"def {block_id(name, index)} : Replay.Piece :=",
                      f"  Replay.basic ({lo}) (rv_sites% {cache} [{lo}, {hi}])", ""])
    if needs_bindings:
        lines.insert(4, "import M0.Code.Blocks.Bindings")
    return "\n".join(lines + ["end M0.Runtime.Blocks", ""])


def tree(entries: list[tuple[int, str]], suffixes: set[int], level: int = 0) -> str:
    if len(entries) == 1:
        return f"(.leaf {entries[0][1]})"
    # Preserve the original pivots. Only subdivide the leaves that gain
    # supplemental branches, balancing the new subtrees by their own PCs.
    original = [pc for pc, _ in entries if pc not in SUPPLEMENTAL_BLOCKS]
    left = (bisect_left(entries, (original[len(original) // 2], ""))
            if len(original) > 1 else len(entries) // 2)
    # Keep an overlapping suffix group together until its longest
    # block can be isolated on the left, including the ISA triple.
    if len(entries) > 2 and entries[left][0] in suffixes:
        while left > 1 and entries[left][0] in suffixes:
            left -= 1
        if entries[left][0] in suffixes:
            end = left + 1
            while end < len(entries) and entries[end][0] in suffixes:
                end += 1
            left = end if end < len(entries) else 1
    split = entries[left][0]
    indent = "\n" + "  " * (level + 2) if len(entries) > 3 else " "
    return (f"(.fork {split:#x}" + indent + tree(entries[:left], suffixes, level + 1)
            + indent + tree(entries[left:], suffixes, level + 1) + ")")


def render_table(spans: Spans, parts: list[str]) -> str:
    lines = ["import M0.Runtime.Program"] + [f"import M0.Code.Blocks.{part}" for part in parts]
    lines += ["", "/-! PC lookup for the observed startup paths, generated by tools/m0_boot_trace.py.",
              "Special instructions are supplied as separate proof-carrying pieces. -/", "",
              "namespace M0.Runtime.Blocks", "", "structure Special where"]
    lines.extend(f"  {name} : Replay.Piece" for name in SPECIAL)
    entries = [(a, block_id(*location(a))) for a, _ in spans]
    suffixes = shared_suffixes(spans)
    entries.extend((a, f"x.{name}") for name, (a, _) in SPECIAL.items())
    return "\n".join(lines + ["", "set_option maxHeartbeats 5000000", "set_option maxRecDepth 32768", "",
                             "def table (x : Special) : Replay.Program :=",
                             "  " + tree(sorted(entries), suffixes), "", "end M0.Runtime.Blocks", ""])


def generate(spans: Spans, windows: Windows, extra_source: str) -> dict[Path, str]:
    parts = []
    outputs = {FOLDER / "Extra.lean": extra_source}
    for i in range(0, len(spans), 128):
        part = f"Part{i//128}"
        parts.append(part)
        outputs[FOLDER / (part + ".lean")] = render_part(spans[i:i+128], windows)
    outputs[FOLDER.with_suffix(".lean")] = render_table(spans, parts)
    return outputs


def report(path: list[int], windows: Windows, spans: Spans) -> dict[str, tuple[int, int, int]]:
    """Check block boundaries and give (blocks, visits, distinct PCs) before each cut."""
    leaders = dict(spans)
    specials = dict(SPECIAL.values())
    cuts = {pc: name for name, pc in CHECKPOINTS.items()}
    seen, result = set(), {}
    n = i = 0
    while i < len(path):
        pc = path[i]
        if pc in cuts:
            result.setdefault(cuts[pc], (n, i, len(seen)))
        if pc in specials:
            stop = specials[pc]
            while i < len(path) and pc <= path[i] < stop:
                seen.add(path[i])
                i += 1
            if i == len(path) or path[i] != stop:
                raise ValueError(f"unexpected special continuation at {pc:#x}")
        else:
            stop = leaders[pc]
            while pc < stop:
                if i == len(path) or pc != path[i]:
                    raise ValueError(f"unexpected edge before {pc:#x}")
                seen.add(pc)
                i += 1
                pc += width(windows[pc][1])
        n += 1
    result["format"] = (n, i, len(seen))
    return result


def shared_suffixes(spans: Spans) -> set[int]:
    """An internal backedge may only share a suffix up to the same transfer."""
    suffixes = set()
    end = 0
    for start, stop in sorted(spans):
        if start < end:
            if stop != end:
                raise ValueError(f"inconsistent overlapping blocks at {start:#x}")
            suffixes.add(start)
        end = stop
    return suffixes


def named_blocks(observed: Spans, supplemental: Spans) -> Spans:
    """Order files by symbol, but dispatch by PC. Counts are not part of the API."""
    by_start = {}
    for start, stop in observed + supplemental:
        if start >= stop or by_start.setdefault(start, stop) != stop:
            raise ValueError(f"conflicting block at {start:#x}")
    return sorted(by_start.items(), key=lambda span: location(span[0]))


def collect(folder: Path, exe: Path) -> tuple[Paths, Windows, Spans, str]:
    traces = {}
    windows = snapshots()
    for harts, (name, pa) in INPUTS.items():
        machine = Boot(folder / "m0.elf", folder / name, exe, pa, harts - 1)
        if harts == 1:
            image = machine.mem.copy()
        traces[harts] = capture(machine)
    # Exercise the status rejection edge using an in-memory variant of
    # virt-4-128. The FDT header and the file on disk stay unchanged.
    pa = 0x85e00000
    variant = Boot(folder / "m0.elf", folder / INPUTS[4][0], exe, pa, 2)
    for offset, old, new in ((556, b"\x08", b"\x06"), (1096, b"okay", b"fail")):
        if variant.read(pa + offset, len(old)) != int.from_bytes(old, "little"):
            raise ValueError("unexpected virt-4-128 layout for the synthetic DTB")
        variant.mem.update(enumerate(new, pa + offset))
    traces[3] = capture(variant)
    pcs = set.union(*map(set, traces.values()))
    supplemental = supplemental_pcs(variant.dis, image)
    pcs.update(supplemental)
    extra_source = extra(pcs, windows, image)
    for pc in pcs:
        word = sum(image[pc - KERNEL + j] << (8 * j) for j in range(4))
        if word != windows[pc][1]:
            raise ValueError(f"stale snapshot at {pc:#x}, regenerate the linked image snapshots")
    spans = named_blocks(partition(traces, windows), list(SUPPLEMENTAL_BLOCKS.items()))
    return traces, windows, spans, extra_source


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="update generated Lean sources")
    mode.add_argument("--check", action="store_true", help="fail on stale generated sources (default)")
    parser.add_argument("--report", action="store_true", help="print counts at each checkpoint")
    parser.add_argument("--artifacts", type=Path, default=ARTIFACTS, help="folder with m0.elf and four DTBs")
    parser.add_argument("--objdump", type=Path, help="use this llvm-objdump executable")
    args = parser.parse_args()

    traces, windows, spans, extra_source = collect(args.artifacts, args.objdump or objdump())
    print(f"{len(spans)} basic blocks, {len(SPECIAL)} special blocks")
    for harts, path in traces.items():
        counts = report(path, windows, spans)
        kind = " (synthetic)" if harts == 3 else ""
        print(f"{harts} hart(s){kind}   blocks   visits   distinct PCs")
        for name, (blocks, steps, unique) in counts.items():
            if args.report or name == "format":
                print(f"  {name:<16} {CHECKPOINTS[name]:#x} {blocks:7d} {steps:8d} {unique:5d}")

    outputs = generate(spans, windows, extra_source)
    if args.write:
        FOLDER.mkdir(parents=True, exist_ok=True)
    stale = []
    for path, source in outputs.items():
        if not path.is_file() or path.read_text(encoding="utf-8") != source:
            if args.write:
                path.write_text(source, encoding="utf-8", newline="\n")
            else:
                stale.append(path.relative_to(ROOT))
    stale.extend(path.relative_to(ROOT) for path in FOLDER.glob("Part[0-9]*.lean") if path not in outputs)
    if stale:
        raise SystemExit("Stale generated files: " + ", ".join(map(str, stale)))
    print(f"{'Generated' if args.write else 'Checked'} {len(outputs)} Lean modules.")


if __name__ == "__main__":
    main()
