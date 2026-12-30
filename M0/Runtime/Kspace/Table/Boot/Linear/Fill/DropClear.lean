import M0.Runtime.Kspace.Table.Boot.Linear.Fill.DropSpec

/-! Execute both stores below the parent guard. The words written
can differ from the previous tags. Their payloads are not touched. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open LeanRV64D MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

namespace Destructor
open DirectMap.Drop
open PadIntegral (Read)
open Report (Word)

variable {m n : Memory} {root limit : PAddr} {i : Nat}

def clearAt (s : State) (i : Nat) : State :=
  ⟨s.regs.set 13 (previous d i),zeroed s.mem i⟩

def atTake (s : State) (limit : PAddr) :=
  clearAt (clearAt (initial s d limit) 1) 0

theorem pushFrame (h : IteratorFrame s) :
    Early.run bodyPC s push imageBank = some (currentPC,spilled s d) := by
  have slot := (spillSlot cursorRoom (by decide +kernel)).1
  have ptr : Stack.addr d + (-16) + 8 = Drop.saved d := by rw [Drop.saved,BitVec.add_assoc]; rfl
  apply Instruction.link (ops := rv_ops% push) (by kernel_rfl)
  erw [PadIntegral.adjust (Stack.addr d + (-16)) (by exact congrArg (· + (-16)) h.stack),
    Segment.store (op := .sd) (va := Drop.saved d) slot.1 (h.space slot.2) (s.regs.get 1)
      (by exact ptr) (by kernel_rfl)]
  rfl

theorem clearOne (slot : ∃ v, Read imageBank s.mem (tag d i) 8 v)
    (pos : s.regs.get 13 = tag d i) (last : s.regs.get 14 = base d + (-16)) (hi : i < 4) :
    Early.run clearPC s clear imageBank =
      some ((if decide (i ≠ 0) then clearPC else Drop.checkPC),clearAt s i) := by
  obtain ⟨_,old⟩ := slot
  have atTag : s.regs.get 13 + 0#64 = tag d i := by rw [pos,BitVec.add_zero]
  have test : bcond .BNE (previous d i) (s.regs.get 14) = decide (i ≠ 0) := by
    rw [last]
    exact clearTest hi
  apply Instruction.link (ops := rv_ops% clear) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := tag d i) old.1 ⟨_,old.2⟩ 0 (by exact atTag),
    Steps.addi (previous d i) (by exact congrArg (· + (-16)) pos),
    PadIntegral.branch (dest := clearPC) (decide (i ≠ 0)) (by decide +kernel)
      (by exact test) (by kernel_rfl)]
  rfl

theorem prepare (h : Ready s root limit) (cursor : s.regs.get 10 = base d) :
    Early.run bodyPC s (before ++ visits 2) imageBank = some (Drop.checkPC,atTake s limit) := by
  have keep := h.afterPush
  have test := boundsRun (s := spilled s d) cursor keep.current
  have init := setupRun (s := bounded (spilled s d) limit) (limit := limit) cursor rfl
  have first := Early.run_chain (pushFrame h.toIteratorFrame) (Early.run_chain test init)
  have start : (initial s d limit).regs.get 13 = tag d 1 := by
    change tag d (Cursor.New.Pack.selected limit - 1) = _
    rw [keep.toUpper.selected]
  have one := clearOne (s := initial s d limit) (keep.lower 1 (by decide)) start rfl (by decide)
  obtain ⟨v,old⟩ := keep.lower 0 (by decide)
  have now : Read imageBank (clearAt (initial s d limit) 1).mem (tag d 0) 8 v :=
    ⟨old.1,(erase (spilled s d).mem 1).keep old.2 (by decide +kernel)⟩
  have two := clearOne (s := clearAt (initial s d limit) 1) ⟨v,now⟩ (previous_succ d 0) rfl (by decide)
  rw [visits,visits,visits,List.append_nil]
  exact Early.run_chain first (Early.run_chain one two)

theorem savedAgain (h : Ready s root limit) :
    Read imageBank (taken (popped s) d limit) (Drop.saved d) 8 (s.regs.get 1) := by
  obtain ⟨slot,_⟩ := spillSlot cursorRoom (by decide +kernel)
  have link := same (h.space slot.2) (s.regs.get 1)
  have one := erase (spilled s d).mem 1
  have two := erase (zeroed (spilled s d).mem 1) 0
  refine ⟨slot.1,(tagWrites _ d limit).keep
    (two.keep (one.keep link (by decide +kernel)) (by decide +kernel)) ?_⟩
  rw [tagAddr,h.view.toUpper.selected]
  decide +kernel

theorem clearedTags (h : Ready s root limit) :
    ∀ i < 4, Read imageBank (taken (popped s) d limit) (tag d i) 8 0 := by
  obtain ⟨_,zero⟩ := h.afterPush.lower 0 (by decide)
  obtain ⟨_,one⟩ := h.afterPush.lower 1 (by decide)
  have two := h.afterClear.active
  have three := h.afterClear.fourth
  have first := erase (spilled s d).mem 1
  have last := erase (zeroed (spilled s d).mem 1) 0
  intro i hi
  have edit := tagWrites (popped s) d limit
  rw [tagAddr,h.view.toUpper.selected] at edit
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases idx with rfl|rfl|rfl|rfl
  · exact ⟨zero.1,edit.keep (same (first.has ⟨_,zero.2⟩) 0) (by decide +kernel)⟩
  · exact ⟨one.1,edit.keep (last.keep (same ⟨_,one.2⟩ 0)
      (by decide +kernel)) (by decide +kernel)⟩
  · rw [taken,tagAddr,h.view.toUpper.selected]
    exact ⟨two.1,same ⟨_,two.2⟩ 0⟩
  exact ⟨three.1,edit.keep three.2 (by decide +kernel)⟩

theorem stackWrites (h : Ready s root limit) :
    Writes s.mem (taken (popped s) d limit) initStackPA initStackSize ∧
    ∀ {a}, RootSlot s.mem a → RootSlot (taken (popped s) d limit) a := by
  have one := erase (spilled s d).mem 1
  have two := erase (zeroed (spilled s d).mem 1) 0
  have three := tagWrites (popped s) d limit
  rw [tagAddr,h.view.toUpper.selected] at three
  refine ⟨(((spillWrites s d).widen (by decide +kernel) (by decide +kernel)).trans
    (one.widen (by decide +kernel) (by decide +kernel))).trans
    ((two.widen (by decide +kernel) (by decide +kernel)).trans
      (three.widen (by decide +kernel) (by decide +kernel))),?_⟩
  intro a slot
  exact (((slot.after (spillWrites s d)).after one).after two).after three

end Destructor
end M0.Runtime.Kspace.Table.Boot.Linear.Fill
