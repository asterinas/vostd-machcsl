import M0.Runtime.Metadata.Borrow.Spec
import M0.Runtime.Metadata.DescriptorComplete
import M0.DeviceTree.Node.Split

/-! The stack span is the original boot stack after the logger has
returned. Descriptor allocation writes only the allocator fields and
the spill slot. Metadata initialization cannot hide this part of the
stack or overwrite the captured lower endpoint. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Node (frame)
open Descriptor (Done Resume)
open Report (Word)
open FrameMeta (metaSP)

set_option maxHeartbeats 460000
set_option maxRecDepth 65536

variable {b : BootConfig} {m : Memory} {q : RegMap} {ys xs : Bytes} {s : State}

private def locations (sp : PAddr) (xs : Saves) :=
  xs.map fun c => sp + c.2.signExtend 64

private def slots :=
  locations metaSP fields ++ (locations metaSP captures ++ locations (metaSP + (-224)) callee)

private theorem getLocations (r : RegMap) (xs : Saves) :
    (assignments r xs).map Prod.fst = locations (r.get 2) xs := by
  simp only [assignments,locations,List.map_map,Function.comp_def]

private theorem location {r : RegMap} (h : r.get 2 = metaSP) :
    (writes r).map Prod.fst = slots := by
  have h₁ : (addresses r).get 2 = r.get 2 := rfl
  have h₂ : (pushed r).get 2 = r.get 2 + (-224) := rfl
  simp only [writes,List.map_append,getLocations,h₁,h₂,h,slots]

private theorem accessSlots : ∀ v ∈ slots, legal v 8 imageBank = true ∧
    (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical v) 8 = true ∧
    (physical v).toNat < Input.Tail.apPA.toNat := by
  have ok : slots.all (fun v => decide (legal v 8 imageBank = true ∧
      (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical v) 8 = true ∧
      (physical v).toNat < Input.Tail.apPA.toNat)) = true := by decide +kernel
  exact fun v hv => of_decide_eq_true (List.all_eq_true.mp ok _ hv)

theorem stackAtExit (p : Plan b) (h : Resume b (frame q ys m))
    (d : Done b (frame q ys m) xs s) :
    Ready s ∧ Word s.mem (Report.metaPA+16) 8 (FrameMeta.trackedStart b) := by
  obtain ⟨t,entry,init⟩ := d.execution
  have sep {a : PAddr} (lo : a.toNat < Input.Tail.apPA.toNat) :
      (Descriptor.spanFor b xs).covers a 8 ≠ true := by
    intro hit
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le lo (Descriptor.above p)) (View.inside_iff.mpr hit).1
  have shape : Shape (Descriptor.extend b (frame q ys m) xs).mem t.mem := by
    rcases entry.writes with ⟨_,e⟩ | ⟨_,e⟩
    · rw [e]
      exact (((Shape.put ..).trans (.put ..)).trans (.put ..)).trans (.put ..)
    rw [e]
    exact (((Shape.put ..).trans (.put ..)).trans (.put ..)).trans (.put ..)
  have start : Word (Descriptor.extend b (frame q ys m) xs).mem
      (Report.metaPA+16) 8 (FrameMeta.trackedStart b) :=
    (cons_word (sep (by decide +kernel))).mpr h.start
  refine ⟨⟨?_,?_⟩,init.keep ?_ (.inr (Nat.le_trans (by decide +kernel) (Descriptor.above p)))⟩
  · rw [location d.stack]
    intro v hv
    obtain ⟨ok,hit,lo⟩ := accessSlots v hv
    refine ⟨ok,init.has (shape.has ⟨(Span.mk initStackPA initStackSize ys).read (physical v) 8,
      (cons_word (sep lo)).mpr ?_⟩)⟩
    exact (head_word (s := ⟨initStackPA,initStackSize,ys⟩) hit).mpr rfl
  · rw [location d.stack]
    decide +kernel
  rcases entry.writes with ⟨_,e⟩ | ⟨_,e⟩
  all_goals
    rw [e]
    exact other (other (other (other start (by decide +kernel) _) (by decide +kernel) _)
      (by decide +kernel) _) (by decide +kernel) _

end M0.Runtime.Metadata.Borrow
