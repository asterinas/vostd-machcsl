import M0.Runtime.Reloc.Family.Layout

/-! Recover the original certificate, with its original postconditions,
from the guarded runs and pure file checks. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {src dt : File} {img : Image} {n : Nat}
namespace Layout

section
local instance : Stack.Window := Stack.Window.deep

theorem discover_ok (a : Layout src dt)
    (field : Geometry.DecodeRoute.offset dt = Geometry.DecodeRoute.offset src)
    (ok : discover img src = true) : Discover.check img dt = true := by
  unfold discover at ok
  unfold Discover.check
  generalize 2549 = blocks at ok ⊢
  split at ok
  · contradiction
  rename_i pc t eq
  rw [(a.memory img).run_ok eq]
  obtain ⟨pcEq,res⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨pcEq,decide_eq_true ?_⟩
  have ans := of_decide_eq_true res
  simp only [Discover.Answer,field] at ans ⊢
  exact ans

theorem reservations_ok (a : Layout src dt) {k : Nat}
    (ok : reservations img src n k) : Reserve.Verified img dt n k := by
  rw [Reserve.Verified,a.off,a.size,a.reserve]
  exact ⟨ok.1,(a.memory img).assemble ok.2.1,(a.initrd img).assemble ok.2.2⟩
end

theorem enter_ok (a : Layout src dt) {r : Child.Route}
    (ok : enter img src r = true) :
    Enter.check img dt r.children.parent r.children.start r.lookupBlocks = true := by
  unfold enter at ok
  split at ok
  · contradiction
  rename_i pc t eq
  rw [Enter.check,(a.cpus img).run_ok eq]
  obtain ⟨pcEq,res⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨pcEq,decide_eq_true ?_⟩
  have ans := of_decide_eq_true res
  simp only [Enter.Answer,a.ptr,a.len] at ans ⊢
  exact ans

theorem child_ok (a : Layout src dt) {f : Child.Frame} {s : Child.Step}
    (ok : Family.child img src f s = true) : Child.check img dt f s = true := by
  unfold Family.child at ok
  split at ok
  · contradiction
  rename_i pc t eq
  rw [Child.check,a.child,(a.iterator img _).run_ok eq]
  obtain ⟨pcEq,res⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨pcEq,decide_eq_true ?_⟩
  have ans := of_decide_eq_true res
  simp only [Child.Answer,a.ptr,a.len,a.name] at ans ⊢
  exact ans

theorem verify (a : Layout src dt) {xs : List Child.Item} {first : Bool} {p pos k : Nat}
    (ok : walk img src xs first = true) (data : items img dt p n xs first pos k = true) :
    Child.verify img dt p n xs first pos k = true := by
  induction xs generalizing first pos k with
  | nil => exact data
  | cons x xs ih =>
    rw [walk,Bool.and_eq_true] at ok
    simp only [items,Bool.and_eq_true] at data
    rw [Child.verify,Bool.and_eq_true]
    refine ⟨?_,ih ok.2 data.2⟩
    rw [Child.Item.valid,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨Bool.and_eq_true_iff.mpr data.1.1,a.child_ok ok.1⟩,data.1.2⟩

end Layout

def Certificate.transfer (c : Certificate img src n) (a : Layout src dt)
    (field : Geometry.DecodeRoute.offset dt = Geometry.DecodeRoute.offset src)
    (cpu : metadata img dt c.route.children n = true) : Reloc.Certificate img dt n := by
  refine ⟨c.args,c.reserved,c.initrd,c.features,c.route,?_,a.discover_ok field c.ram,
    a.reservations_ok c.tables,c.globals,(a.features img).assemble c.probe,?_⟩
  · rw [Args.Verified,a.chosen]
    exact (a.args img).assemble c.chosen
  · rw [metadata,Bool.and_eq_true] at cpu
    rw [Child.Route.valid,Bool.and_eq_true,Child.Schedule.valid,Bool.and_eq_true]
    exact ⟨a.enter_ok c.cpus,cpu.1,a.verify c.children cpu.2⟩

end M0.Runtime.Reloc.Family
