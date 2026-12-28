"""Regenerate the PC-indexed Lean table for startup after find_node entry.

Usage from the repository root:
    python tools/m0_boot_trace.py --check --report
    python tools/m0_boot_trace.py --write

The four inputs and a synthetic variant are described in docs/m0.md. The
allocator also has branches for RAM reaching or exceeding 4 GiB. These
blocks are checked against the ELF independently of the example runs.
All traces are proposals. The generated files contain only instruction boundaries,
additional fetch windows and a lookup tree. Lean checks instruction bytes,
operands, control flow and memory operations for the actual input.
"""

from __future__ import annotations

import argparse
import re
from bisect import bisect_left
from pathlib import Path

from m0_rust_trace import Candidate, IMAGE, KA, KERNEL, LINEAR, MASK, objdump, signed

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
AP = 0xFFFFFFFF80259BF8
FILL = 0xFFFFFFFF802784CE
ANCHORS = {**{v: f"KA.{k}" for k, v in KA.items()}, AP: "apOnceStart", FILL: "fillStart"}

# Append blocks absent from the example runs in a separate, stable order.
# Proofs refer to the original b0 ... b682 identifiers directly.
ALLOCATOR_BLOCKS = {
    KA["allocatorInit"] + start: KA["allocatorInit"] + stop
    for start, stop in (
        (0xce, 0xd0), (0xfa, 0xfe), (0xfe, 0x100),
        (0x100, 0x120), (0x120, 0x12a), (0x19e, 0x1a8),
    )
}
# A low-pool miss continues at +0x7c. Both failure branches enter
# the unlock sequence at +0x9e, skipping the successful cursor store.
# Keep the complete success block (+0x9a) and reuse its five-row suffix.
UNLOCK = KA["earlyAlloc"] + 0x9e
ALLOCATOR_BLOCKS.update({
    KA["earlyAlloc"] + start: KA["earlyAlloc"] + stop
    for start, stop in (
        (0x7c, 0x84), (0x84, 0x92), (0x92, 0x96), (0x96, 0x9a), (0x9e, 0xac),
    )
})

# After write_log_record returns, compute the requested descriptor array,
# call early_alloc, check its Option discriminant and initialize the descriptor slots.
ALLOCATOR_BLOCKS.update({
    KA["frameMeta"] + start: KA["frameMeta"] + stop
    for start, stop in (
        (0x146, 0x150), (0x150, 0x160), (0x160, 0x16e),
        (0x16e, 0x174), (0x174, 0x178), (0x178, 0x18a), (0x18a, 0x1ae),
    )
})

# The addresses denote entry and continuation, so the interval can
# contain skipped instructions (e.g. the SIE branch in logStatus).
SPECIAL = {
    "isa": (KA["isaSlow"] + 0xe, KA["isaSlow"] + 0x2e),
    "logger": (KA["setLogger"] + 0xa, KA["setLogger"] + 0x16),
    "allocator": (KA["allocatorInit"] + 0x16, KA["allocatorInit"] + 0x1a),
    "earlyAlloc": (KA["earlyAlloc"] + 0xe, KA["earlyAlloc"] + 0x12),
    "apOnce": (AP + 0xe, AP + 0x2e),
    "cpuStatus": (KA["ostdInit"] + 0x98, KA["ostdInit"] + 0xa0),
    "logStatus": (KA["writeLog"] + 0x86, KA["writeLog"] + 0x94),
    "serial": (KA["writeLog"] + 0xa2, KA["writeLog"] + 0xc6),
}
CHECKPOINTS = {
    "find": KA["nodeFind"],
    "chosen": KA["infoSlow"] + 0xd0,
    "args": KA["infoSlow"] + 0xfe,
    "regions": KA["parse_memory_regions"],
    "iterator": KA["parse_memory_regions"] + 0xb8,
    "dram": KA["parse_memory_regions"] + 0x220,
    "reserved": KA["parse_memory_regions"] + 0x23c,
    "collect": KA["normalizeRegions"],
    "normalize": KA["infoSlow"] + 0x148,
    "publish": KA["riscv_boot"] + 0x182,
    "cpus": KA["extensionInit"] + 0x6c,
    "isa": KA["isaSlow"] + 0xe,
    "isaDone": KA["ostdInit"] + 0x12,
    "allocator": KA["ostdInit"] + 0x1a,
    "logger": KA["ostdInit"] + 0x7a,
    "processorCount": KA["ostdInit"] + 0x82,
    "bsp": KA["ostdInit"] + 0x98,
    "cpuLocal": KA["ostdInit"] + 0xb6,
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
        self.store(top - 0x98, KA["infoOnce"] + 0x26)
        self.store(top - 0x88, KA["riscv_boot"] + 0x182)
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
    return """import MachCSL.Tactic.Code

/-! Supplementary fetch windows for multi-hart startup.
Generated by tools/m0_boot_trace.py. The ELF is checked separately. -/

namespace M0.Runtime.Blocks

def apOnceStart : BitVec 64 := 0xffffffff80259bf8
def fillStart : BitVec 64 := 0xffffffff802784ce

def extraSnapshot : MachCSL.Binary.Snapshot :=
  [""" + ",\n   ".join(rows) + """]

end M0.Runtime.Blocks
"""


def relative(pc: int, base: int) -> str:
    return ANCHORS[base] + (f" + {pc-base:#x}" if pc != base else "")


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


def allocator_pcs(dis: dict[int, tuple[str, str]], image: dict[int, int]) -> set[int]:
    """Check instruction boundaries and reject any internal control transfer."""
    pcs = set()
    for start, stop in ALLOCATOR_BLOCKS.items():
        pc = start
        while pc < stop:
            if pc not in dis:
                raise ValueError(f"no instruction at allocator PC {pc:#x}")
            word = sum(image[pc - KERNEL + j] << (8 * j) for j in range(4))
            nxt = pc + width(word)
            if nxt > stop or (transfer(word) and nxt != stop):
                raise ValueError(f"invalid allocator block end {stop:#x} at {pc:#x}")
            pcs.add(pc)
            pc = nxt
    return pcs


def render_part(spans: Spans, start: int, windows: Windows) -> str:
    lines = ["import M0.Runtime.Replay", "import M0.Runtime.Early.EarlyDecode", "import M0.Code.InitImage",
             "import M0.Code.Blocks.Extra", "",
             "/-! Candidate block boundaries generated by tools/m0_boot_trace.py.",
             "Lean decodes the bytes from the snapshots and validates each site. -/", "",
             "namespace M0.Runtime.Blocks", "",
             "set_option maxHeartbeats 2000000", "set_option maxRecDepth 8192", ""]
    for i, (a, b) in enumerate(spans, start):
        anchor = max(x for x in ANCHORS if x <= a)
        lo, hi = relative(a, anchor), relative(b, anchor)
        cache = windows[a][0]
        lines.extend([f"def b{i} : Replay.Piece :=",
                      f"  Replay.basic ({lo}) (rv_sites% {cache} [{lo}, {hi}])", ""])
    return "\n".join(lines + ["end M0.Runtime.Blocks", ""])


def tree(entries: list[tuple[int, str]], level: int = 0) -> str:
    if len(entries) == 1:
        return f"(.leaf {entries[0][1]})"
    # Preserve the original pivots. Only subdivide the leaves that gain
    # allocator branches, balancing the new subtrees by their own PCs.
    original = [pc for pc, _ in entries if pc not in ALLOCATOR_BLOCKS]
    left = (bisect_left(entries, (original[len(original) // 2], ""))
            if len(original) > 1 else len(entries) // 2)
    split = entries[left][0]
    indent = "\n" + "  " * (level + 2) if len(entries) > 3 else " "
    return (f"(.fork {split:#x}" + indent + tree(entries[:left], level + 1)
            + indent + tree(entries[left:], level + 1) + ")")


def render_table(spans: Spans, parts: list[str]) -> str:
    lines = ["import M0.Runtime.Program"] + [f"import M0.Code.Blocks.{part}" for part in parts]
    lines += ["", "/-! PC lookup for the observed startup paths, generated by tools/m0_boot_trace.py.",
              "Special instructions are supplied as separate proof-carrying pieces. -/", "",
              "namespace M0.Runtime.Blocks", "", "structure Special where"]
    lines.extend(f"  {name} : Replay.Piece" for name in SPECIAL)
    entries = [(a, f"b{i}") for i, (a, _) in enumerate(spans)]
    entries.extend((a, f"x.{name}") for name, (a, _) in SPECIAL.items())
    return "\n".join(lines + ["", "set_option maxHeartbeats 5000000", "set_option maxRecDepth 32768", "",
                             "def table (x : Special) : Replay.Program :=",
                             "  " + tree(sorted(entries)), "", "end M0.Runtime.Blocks", ""])


def generate(spans: Spans, windows: Windows, extra_source: str) -> dict[Path, str]:
    parts = []
    outputs = {FOLDER / "Extra.lean": extra_source}
    for i in range(0, len(spans), 128):
        part = f"Part{i//128}"
        parts.append(part)
        outputs[FOLDER / (part + ".lean")] = render_part(spans[i:i+128], i, windows)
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
    supplemental = allocator_pcs(variant.dis, image)
    shared = {pc for pc in supplemental if UNLOCK <= pc < ALLOCATOR_BLOCKS[UNLOCK]}
    if supplemental & pcs != shared:
        raise ValueError("unexpected allocator overlap outside the shared unlock sequence")
    pcs.update(supplemental)
    extra_source = extra(pcs, windows, image)
    for pc in pcs:
        word = sum(image[pc - KERNEL + j] << (8 * j) for j in range(4))
        if word != windows[pc][1]:
            raise ValueError(f"stale snapshot at {pc:#x}, regenerate the linked image snapshots")
    spans = partition(traces, windows)
    spans.extend(ALLOCATOR_BLOCKS.items())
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
