import M0.Certificates.Family.Traversal
import M0.Certificates.Family.Transfer

/-! Reuse a traversal independently of the selected ISA and property
queries. Equal masks keep the *guarded* result available for later
composition. The CPU choices and final count are checked on the target. -/
namespace M0.Runtime.Reloc.Family
open MachCSL M0.Early M0.Mapped

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

section
variable [Stack.Window] {h : Mask} {d e : Data}

private theorem Compatible.guardedSites (a : Compatible h d e)
    (pc : PAddr) (s : Model) (xs : List Site) :
    sites h e pc s xs = sites h d pc s xs := by
  induction xs generalizing pc s with
  | nil => rfl
  | cons i xs ih =>
    rw [sites,sites]
    split
    · rename_i ok
      rw [a.act_eq _ _ ok.2]
      exact congrArg (Option.bind _) (funext fun q => ih q.1 q.2)
    · rfl

/-- The mask prevents the guard from accepting a read on one side and
rejecting it on the other. Both successes and failures are preserved. -/
theorem Compatible.guardedRun (a : Compatible h d e)
    (pc : PAddr) (s : Model) (n : Nat) :
    run h e pc s n = run h d pc s n := by
  induction n generalizing pc s with
  | zero => rfl
  | succ n ih =>
    have eq : step h e pc s = step h d pc s := by
      simp only [step,a.guardedSites]
    rw [run,run,eq]
    exact congrArg (Option.bind _) (funext fun q => ih q.1 q.2)

end

variable {img : Image} {src dt : File} {n m : Nat}

namespace Agreement
variable (a : Agreement (scanMask src) src dt) (same : scanMask dt = scanMask src)
include a same

theorem guardedMemory (img : Image) (k : Nat) (field : bankSignature dt = bankSignature src) :
    discover img dt k = discover img src k := by
  letI : Stack.Window := .deep
  unfold discover
  rw [same,(a.memory img).guardedRun]
  obtain ⟨location,widths⟩ := Prod.mk.inj field
  split
  · rename_i h
    rw [h]
  rename_i pc t h
  rw [h]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Discover.Answer,location,widths]

theorem guardedEnter (img : Image) (r : Child.Route) :
    enter img dt r = enter img src r := by
  unfold enter
  rw [same,(a.cpus img).guardedRun]
  split
  · rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Enter.Answer,a.ptr,a.len]

theorem guardedChild (img : Image) (f : Child.Frame) (s : Child.Step) :
    Family.child img dt f s = Family.child img src f s := by
  unfold Family.child
  rw [same,a.child,(a.iterator img _).guardedRun]
  split
  · rfl
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  simp only [Child.Answer,a.ptr,a.len,a.name]

theorem guardedWalk (img : Image) (xs : List Child.Item) (first : Bool) :
    walk img dt xs first = walk img src xs first := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih =>
    rw [walk,walk,a.guardedChild same,ih]

end Agreement

namespace Traversal

/-- The target may have a different number of selected harts. Read
each CPU's status and properties again for the new metadata proof. -/
def retarget (t : Traversal img src n)
    (a : Agreement (scanMask src) src dt) (same : scanMask dt = scanMask src)
    (field : bankSignature dt = bankSignature src)
    (cpu : metadata img dt (schedule img dt t.route.children) m = true) :
    Traversal img dt m where
  memoryBlocks := t.memoryBlocks
  route := {t.route with children := schedule img dt t.route.children}
  memory := (a.guardedMemory same img _ field).trans t.memory
  cpus := (a.guardedEnter same img t.route).trans t.cpus
  children := by
    change walk img dt (t.route.children.items.map (classify img dt)) true = true
    rw [walk_classify,a.guardedWalk same,t.children]
  cpuFile := cpu

end Traversal
end M0.Runtime.Reloc.Family
