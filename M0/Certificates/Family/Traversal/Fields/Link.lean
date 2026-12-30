import M0.Certificates.Family.Traversal.Fields.Proof

/-! Turn the stronger source guard into the ordinary target traversal.
The file decoder, CPU classifications, ISA and ancillary queries keep
their original obligations. The old ISA mask is never transported. -/
namespace M0.Runtime.Reloc.Family.Traversal.Fields
open MachCSL M0.Early M0.Mapped Allocation Allocation.Processors Node.Cpus
open Family.Queries

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable {img : Image} {src dt : File} {fields : List Hole} {n : Nat}
namespace Match
variable (a : Match src dt fields)
include a

theorem ram (ok : Fields.memory img src fields n = true) :
    discover img dt n = true := by
  letI : Stack.Window := .deep
  dsimp only [Fields.memory] at ok
  split at ok
  · contradiction
  rename_i pc t eq
  rw [discover,reuseRun a.weaker (a.agree.memory img) eq]
  obtain ⟨loc,width⟩ := Prod.mk.inj a.bank
  simp only [Bool.and_eq_true,decide_eq_true_eq,Discover.Answer,loc,width] at ok ⊢
  exact ok

theorem entry {r : Child.Route} (ok : processors img src fields r = true) :
    enter img dt r = true := by
  dsimp only [processors] at ok
  split at ok
  · contradiction
  rename_i pc t eq
  rw [enter,reuseRun a.weaker (a.agree.cpus img) eq]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Enter.Answer,a.agree.ptr,a.agree.len] at ok ⊢
  exact ok

theorem child {f : Child.Frame} {s : Child.Step} (ok : Fields.step img src fields f s = true) :
    Family.child img dt f s = true := by
  dsimp only [Fields.step] at ok
  split at ok
  · contradiction
  rename_i pc t eq
  rw [Family.child,a.agree.child,reuseRun a.weaker (a.agree.iterator _ _) eq]
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  simp only [Child.Answer,a.agree.ptr,a.agree.len,a.agree.name] at ok ⊢
  exact ok

theorem children {xs : List Child.Item} {first : Bool}
    (ok : Fields.children img src fields xs first = true) : walk img dt xs first = true := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih =>
    rw [Fields.children,Bool.and_eq_true] at ok
    exact Bool.and_eq_true_iff.mpr ⟨a.child ok.1,ih ok.2⟩
end Match

/-- The target may have a different number of enabled CPUs. The cache
supplies only the traversal, so a changed ISA requires target evidence. -/
def Cache.retarget (c : Cache img src fields) (ok : Match src dt fields)
    (cpu : metadata img dt (schedule img dt c.route.children) n = true) :
    Family.Traversal img dt n where
  memoryBlocks := c.blocks
  route := {c.route with children := schedule img dt c.route.children}
  memory := ok.ram c.ram
  cpus := ok.entry c.entry
  children := by
    change Family.walk img dt (c.route.children.items.map (classify img dt)) true = true
    rw [walk_classify]
    exact ok.children c.walk
  cpuFile := cpu

/-- Same API as Traversal.Library. The usual `verify_input ... using_traversal`
command supplies a fresh ISA check and the remaining queries on the target. -/
def Cache.derive (img : Image) (dt : File) (n : Nat) (c : Cache img src fields) :
    Option (Family.Traversal img dt n) :=
  if ok : (accepts src dt fields &&
      metadata img dt (schedule img dt c.route.children) n) = true then
    some (c.retarget (Match.check (Bool.and_eq_true_iff.mp ok).1) (Bool.and_eq_true_iff.mp ok).2)
  else none

end M0.Runtime.Reloc.Family.Traversal.Fields
