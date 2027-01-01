import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend.Spec

/-! The selected guard fixes the number of pages already consumed
during cursor construction. No additional cache-size assumption is needed
for either subsequent call inside CursorMut::map. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DirectMap
open Cursor.New
open Cursor.Dfs.Start (Depth)
open Report (Word)
open PadIntegral (Read)
open DirectMap.Resume (Step)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child parent : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i d : Nat}
    {g : Pack.Guard} {inv : Cached.Inventory} {l : Depth} {step : Step}
    {m n : Memory}

theorem enough (r : FreeRAM) (a : PAddr) (current : livePage b = .large (depth step)) :
    credit step ≤ (inventory b r a).pending.length := by
  have count := reserveSize b r a
  by_cases low : lower b = true
  · rw [livePage,ite_eq_left low] at current
    by_cases more : Allocate.deeper b = true
    · rw [ite_eq_left more] at current
      contradiction
    rw [ite_eq_right more] at current
    rw [inventory,ite_eq_left low,Allocate.inventory,ite_eq_right more,
      Cached.spend_pending,List.length_drop]
    cases step with
    | third => cases current
    | second => change 4 ≤ _; omega
  rw [inventory,ite_eq_right low]
  exact Nat.le_trans (by cases step <;> decide) count

theorem inactive (obj : cursor b m child g) (unused : g.tag (nextGuard step).index = 0) :
    Gap m step := by
  have tag := obj.tags _ (nextGuard step).bound
  obtain ⟨old,payload⟩ := obj.payload _ (nextGuard step).bound
  rw [unused] at tag
  have pair : BitVec.ofNat 64 (16 * (nextGuard step).index) = step.offset := by
    cases step <;> rfl
  have off : BitVec.ofNat 64 (16 * (nextGuard step).index + 8) = step.offset + 8 := by
    cases step <;> rfl
  rw [pair] at tag
  rw [off,← BitVec.add_assoc] at payload
  exact ⟨tag,old,payload⟩

theorem inactiveTags (live : g.level.setWidth 8 = (depth step).level) :
    g.tag (nextGuard step).index = 0 ∧
    (step = .third → g.tag (nextGuard .second).index = 0) := by
  rcases g.cases with rfl|rfl|rfl|rfl <;> cases step <;>
    first | contradiction | exact ⟨rfl, by intro h; first | contradiction | rfl⟩

theorem initial (h : Entered img b s t z r a x word parent)
    (small : Cursor.wide b.limit = false) (current : livePage b = .large (depth step)) :
    Source img b t (Walk.initial z) (node b r a parent) a (node b r a parent) word (guard b) (inventory b r a) step := by
  have tag : (guard b).level.setWidth 8 = (depth step).level := by
    rw [← liveLevel small,current]
    rfl
  obtain ⟨active,below⟩ := inactiveTags tag
  have rank : Read imageBank z.mem (origin + 104) 1 step.byte := by
    have level := h.post.fields.level
    rw [current] at level
    cases step <;> exact level
  have belowRoot {g : Pack.Guard} (live : g.level.setWidth 8 = (depth step).level) :
      (nextGuard step).index < g.index := by
    rcases g.cases with rfl|rfl|rfl|rfl <;> cases step <;> first | contradiction | decide
  exact ⟨⟨⟨h.gp,⟨h.post.cursor,h.post.tag,h.post.factor,h.post.bias⟩,h.post.arg,rfl,rfl⟩,
    ⟨h.post.saved,h.post.request,h.post.fields.current,h.post.fields.start,CursorRange.ofObject h.object⟩,
    rank,inactive h.object active,fun top => inactive h.object (below top),
    liveHeader (z := z) h small,belowRoot tag⟩,
    h.supply.resize (by
      have le := enough r a current
      cases step <;> exact le),tag,h.supply.away⟩

theorem route (current : livePage b = .large l) (less : (width b).tag < l.tag) :
    ∃ step, l = depth step ∧
      ((width b = target step ∧ double b = false) ∨
       (step = .third ∧ width b = .base ∧ double b = true)) := by
  rw [double,current]
  generalize width b = page at *
  cases l with
  | fourth =>
    unfold livePage at current
    split at current
    · split at current <;> cases current
    cases current
  | third =>
    refine ⟨.third,rfl,?_⟩
    cases page with
    | base => exact .inr ⟨rfl,rfl,rfl⟩
    | large j =>
      cases j with
      | second => exact .inl ⟨rfl,rfl⟩
      | _ => exact False.elim (by revert less; decide +kernel)
  | second =>
    refine ⟨.second,rfl,?_⟩
    cases page with
    | base => exact .inl ⟨rfl,rfl⟩
    | large j => cases j <;> exact False.elim (by revert less; decide +kernel)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
