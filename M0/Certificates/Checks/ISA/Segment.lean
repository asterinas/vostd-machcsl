import M0.Certificates.Checks.Path
import M0.Certificates.Checks.ISA.Frames
import M0.Certificates.Checks.ISA.Reads

/-! A stored cut can be replaced by a parameterized segment only when
all boundary data and observed reads agree. Its conclusion uses the
original guarded evaluator. -/
namespace M0.Runtime.Reloc.Pattern.ISA
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

structure Segment where
  initial : Snapshot
  final : Snapshot
  reads : Footprint
  count : Nat
  path : Path

namespace Segment

def checked (s : Segment) : Bool :=
  match s.path.run s.reads writable s.initial.pc s.initial.state s.count with
  | none => false
  | some (pf,t) => pf == s.final.pc && decide (Same t s.final.state)

theorem correct {s : Segment} {p : Params} {dt : File} {img : Image} {h : Family.Mask}
    (code : s.checked = true)
    (obs : (Probe.accepts s.reads p h (Feature.framed img dt) &&
      s.path.valid p h (Feature.framed img dt)) = true) :
    Family.advance h (Feature.framed img dt) (s.initial.cut p) s.count =
      some (s.final.cut p) := by
  unfold checked at code
  split at code
  · contradiction
  rename_i pf t hit
  obtain ⟨pc,eq⟩ := Bool.and_eq_true_iff.mp code
  obtain ⟨obs,valid⟩ := Bool.and_eq_true_iff.mp obs
  have rr := Path.run_ok (u := writable) rfl obs valid hit
  rw [beq_iff_eq.mp pc,Same.eq (of_decide_eq_true eq)] at rr
  unfold Family.advance Snapshot.cut
  rw [Cut.thaw]
  change (Family.run h _ s.initial.pc _ _).map _ = _
  rw [rr]
  rfl

end Segment

def probe : Segment := ⟨entry,output,probeReads,4860,.plain⟩

set_option maxHeartbeats 64000000 in
theorem probeChecked : probe.checked = true := by kernel_rfl

end M0.Runtime.Reloc.Pattern.ISA
