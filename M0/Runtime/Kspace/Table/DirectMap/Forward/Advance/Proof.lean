import M0.Runtime.Kspace.Table.DirectMap.Forward.Advance.Spec
import M0.Runtime.Kspace.Table.DirectMap.Forward.Inside.Link

/-! Common observable result of the three exits. A pop clears one
tag and changes the live level. The caller may still use the original
guard level and the callee-saved registers. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Advance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s t : State} {base sp start : PAddr} {l g : Page}

theorem atLevel (h : PostAt s t base sp start l) : Inside.Post s t base sp start l := by
  refine ⟨h.stack,h.ra,h.value,?_,h.edits⟩
  intro k safe
  apply h.keeps
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe ⊢
  grind only

theorem lower (le : l.tag ≤ g.tag) (ne : l.tag ≠ g.tag) : bcond .BGEU l.tag g.tag = false := by
  rw [BitVec.le_def] at le
  rw [Ne,← BitVec.toNat_inj] at ne
  simp only [bcond,BitVec.ult]
  simp [show l.tag.toNat < g.tag.toNat by omega]

theorem sameSites : rows ⊆ Boundary.rows := by
  intro x hit
  simp only [rows,Boundary.rows,code,List.map_append,List.mem_append] at hit ⊢
  grind only

theorem innerSites : insideRows ⊆ Boundary.rows := by
  intro x hit
  simp only [insideRows,Boundary.rows,code,List.map_append,List.mem_append] at hit ⊢
  grind only

theorem Post.fields (h : Post s t base sp start l g) :
    t.regs.get 2 = sp ∧ t.regs.get 1 = s.regs.get 1 ∧
    Read imageBank t.mem (base + 80) 8 (advanceAt start l) ∧
    (∀ k : BitVec 5, k ∉ [1,2,5,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k) ∧
    (Walk.StackSpace s.mem → Walk.StackSpace t.mem) := by
  have tr := h.trace
  split at tr
  · obtain ⟨_,_,_,a,b,c,d⟩ := tr.edits
    exact ⟨tr.stack,tr.ra,tr.value,tr.keeps,fun before _ ok =>
      d.has (c.has (b.has (a.has (before ok))))⟩
  obtain ⟨_,a,b⟩ := tr.edits
  exact ⟨tr.stack,tr.ra,tr.value,tr.keeps,fun before _ ok => b.has (a.has (before ok))⟩

theorem Post.levels (h : Post s t base sp start l g) (before : ReadyAt s base sp start l g)
    (below : (physical (base + 80)).toNat + 8 ≤ (physical (base + 104)).toNat)
    (above : (physical (base + 80)).toNat + 8 ≤ (physical (base + 105)).toNat) :
    Read imageBank t.mem (base + 104) 1 (nextLevel l g start).level ∧
      Read imageBank t.mem (base + 105) 1 g.level := by
  have tr := h.trace
  unfold nextLevel
  split
  next hit =>
    rw [ite_eq_left hit] at tr
    exact ⟨tr.level,tr.current⟩
  next miss =>
    rw [ite_eq_right miss] at tr
    obtain ⟨_,a,b⟩ := tr.edits
    exact ⟨⟨before.level.1,b.keep (a.keep before.level.2
      (.inl (Nat.le_trans before.below before.low))) (.inl below)⟩,
      ⟨before.current.1,b.keep (a.keep before.current.2
      (.inl (Nat.le_trans before.below before.high))) (.inl above)⟩⟩

end M0.Runtime.Kspace.Table.DirectMap.Forward.Advance
