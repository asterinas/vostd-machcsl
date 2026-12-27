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
using this single parameter and restore the five masked stack cells. -/
def anchor : Arg → Arg
  | .ptr w =>
    if w.axis = .body then .ptr (Word.val (w.low+624))
    else if w.axis = .names then .ptr (w.shift 1536) else .ptr w
  | .lit w =>
    if w.axis = .remaining then .lit ⟨.names,w.low+404⟩
    else if w.axis = .names then .lit (w.shift 1536)
    else if w.axis = .outer then .literal w.low else .lit w
  | .reg r => .reg r

def target : Snapshot :=
  let cells := entry.cells.map fun c => {c with value := anchor c.value}
  ⟨entry.pc,entry.regs.map anchor,
   cells.take 79 ++ [⟨0x3cd8,8,.literal 0xfffffffffc2111ad⟩,
    ⟨0x3ce0,8,.literal 0x3ffffffffff⟩,⟨0x3ce8,8,.literal 0⟩] ++ cells.drop 79 ++ init.cells⟩

def room (k : Nat) := decide (k < 0x3ee8)

def count := 3947

def checked : Bool :=
  match run reads room init.pc init.state count with
  | none => false
  | some (pf,t) => pf == target.pc && decide (Same t target.state)

set_option maxHeartbeats 64000000 in
theorem code : checked = true := by kernel_rfl

theorem correct {img : Image} {dt : File} {p : Params} {h : Family.Mask}
    (obs : Probe.accepts reads p h (Feature.data img dt) = true) :
    Family.advance h (Feature.data img dt) (init.cut p) count = some (target.cut p) := by
  have ok := code
  unfold checked at ok
  split at ok <;> try contradiction
  rename_i pf t k
  obtain ⟨pc,eq⟩ := Bool.and_eq_true_iff.mp ok
  have rr := run_ok (writable := room) rfl obs k
  rw [beq_iff_eq.mp pc,Same.eq (of_decide_eq_true eq)] at rr
  unfold Family.advance Snapshot.cut
  rw [Cut.thaw]
  change (Family.run h _ init.pc _ _).map _ = _
  rw [rr]
  rfl

end Lead
end M0.Runtime.Reloc.Pattern.ISA
