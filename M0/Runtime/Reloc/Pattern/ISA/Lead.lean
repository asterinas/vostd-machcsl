import M0.Runtime.Reloc.Pattern.ISA.LeadReads
import M0.Runtime.Reloc.Pattern.ISA.Frames
import M0.Runtime.Reloc.Pattern.Sound

/-! ISA initialization through the first status read. This code executes
before the mask words are protected. At the handoff all 205 stack cells
must match, including the original masks and both saved copies. -/
namespace M0.Runtime.Reloc.Pattern.ISA
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace Lead

def init : Snapshot :=
  ⟨KA.cpus, (List.range 32).map fun i => match i with
    | 1 => .literal (KA.extensionInit+0x6c)
    | 2 => .literal KernelInit.frameSP
    | 10 => .literal (KernelInit.frameSP+0x90)
    | 11 => .literal KA.deviceTree
    | _ => .reg (BitVec.ofNat 5 i),
   [⟨0x3cf0,8,.literal 0xfffffffffc2111ad⟩,⟨0x3cf8,8,.literal 0x3ffffffffff⟩]⟩

/-- The first CPU has a fixed location, and the end of the structure
block determines the strings base. Re-express the generic entry cut
using the observed width and relocation, and restore the five masked stack cells. -/
def anchor (f : Form) : Arg → Arg
  | .ptr w =>
    if w.axis = .body then .ptr (Word.val (w.low+624))
    else if w.axis = .names then .ptr (w.shift 1536) else .ptr w
  | .lit w =>
    if w.axis = .remaining then .lit ⟨.names,w.low+404⟩
    else if w.axis = .names then .lit (w.shift 1536)
    else if w.axis = .outer then .literal (w.low + Ascii.idx (f.length-5)) else .lit w
  | .reg r => .reg r

def target (f : Form) : Snapshot :=
  let cells := entry.cells.map fun c => {c with value := anchor f c.value}
  ⟨entry.pc,entry.regs.map (anchor f),
   cells.take 79 ++ [⟨0x3cd8,8,.literal 0xfffffffffc2111ad⟩,
    ⟨0x3ce0,8,.literal 0x3ffffffffff⟩,⟨0x3ce8,8,.literal 0⟩] ++ cells.drop 79 ++ init.cells⟩

private def letter (i : PAddr) (a : Axis) : List Probe :=
  [.lb,.lbu].map fun op => ⟨.ptr (Word.val i),op,.lit ⟨a,1⟩⟩

def footprint (f : Form) : Footprint :=
  let extra := letter 632 .digit ++ (match f with
    | .one => [Lead.fixed 633 .lbu 0]
    | .two => letter 633 .second ++ [Lead.fixed 634 .lbu 0]
    | .three => letter 633 .second ++ letter 634 .third ++ [Lead.fixed 635 .lbu 0])
  let keep := fun (q : Probe) => match q.addr with
    | .ptr w => !(w.axis == .fixed && (w.low == 632 || w.low == 633))
    | _ => true
  ⟨index,Lead.reads.buckets.mapIdx fun i xs =>
    xs.filter keep ++ extra.filter (fun q => index q.addr == i)⟩

def room (k : Nat) := decide (k < 0x3ee8)

def count : Form → Nat
  | .one => 3947
  | .two => 3955
  | .three => 3961

def checked (f : Form) : Bool :=
  match run (footprint f) room init.pc init.state (count f) with
  | none => false
  | some (pf,t) => pf == (target f).pc && decide (Same t (target f).state)

set_option maxHeartbeats 64000000 in
theorem code (f : Form) : checked f = true := by
  cases f <;> kernel_rfl

end Lead
end M0.Runtime.Reloc.Pattern.ISA
