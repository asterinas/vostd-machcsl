import M0.Runtime.Metadata.Borrow.Mapping.Spec
import M0.Runtime.Metadata.Borrow.Grow.Proof

/-! Relate the replay boundary to actual cursor movement, and compose
the memory footprints of successive descriptor iterations. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open M0.Early

theorem FrameWrites.trans {m o p : Memory} (left : FrameWrites m o) (right : FrameWrites o p) :
    FrameWrites m p :=
  ⟨left.shape.trans right.shape,fun h a b c => right.keep (left.keep h a b c) a b c⟩

theorem FrameWrites.refl (m : Memory) : FrameWrites m m :=
  ⟨.refl m,fun h _ _ _ => h⟩

end M0.Runtime.Metadata.Borrow.Captured

namespace M0.Runtime.Metadata.Borrow.Mapping
open MachCSL LeanRV64D M0.Early M0.Mapped Pools Allocation
open Iris Iris.BI Iris.ProofMode
open Reserve (Level)
open Captured (Live Supply FrameWrites)
set_option maxRecDepth 65536
set_option maxHeartbeats 2100000
variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {s u t : State}
    {i a pa pc exit word : PAddr} {l : Level} {bank : RamBank}
    {tree : Tree.Model} {n : Nat} {goal : Goal}


theorem Policy.keep (policy : Policy s word) (w : FrameWrites s.mem u.mem) : Policy u word :=
  ⟨w.word policy.armed,w.word policy.isa⟩

theorem endpoint_zero (c : Cursors) (exit : PAddr) : endpoint c 0 exit = exit := by
  simp [endpoint]

theorem endpoint_full (room : n * 4096 ≤ Captured.directBytes c) :
    endpoint c n exit = exit := by
  rw [endpoint.eq_def,ite_eq_left room]

theorem endpoint_step (supply : Supply b c r) (selected : Grow.child c = some a) :
    endpoint c (n+1) exit = endpoint (c.step 4096).2 n exit := by
  obtain ⟨hit,mapped⟩ := Grow.child_eq.mp selected
  have paid := supply.spent hit mapped
  rw [endpoint]
  split
  · exact (endpoint_full (by omega)).symm
  simp only [selected,Option.isSome_some,ite_true]

theorem endpoint_stop (supply : Supply b c r) (stop : Grow.child c = none) :
    endpoint c (n+1) exit = Allocate.dest c := by
  have small : ¬4096 ≤ Captured.directBytes c := by
    intro bound
    obtain ⟨a,hit,mapped⟩ := supply.one.mpr bound
    have selected := Grow.child_eq.mpr ⟨hit,mapped⟩
    rw [stop] at selected
    contradiction
  rw [endpoint,ite_eq_right (by omega)]
  simp [stop]

theorem Reached.earlier (first : FrameWrites s.mem u.mem)
    (post : Reached b exit pc goal u r tree t) : Reached b exit pc goal s r tree t :=
  ⟨first.trans post.writes,post.result⟩

end M0.Runtime.Metadata.Borrow.Mapping
