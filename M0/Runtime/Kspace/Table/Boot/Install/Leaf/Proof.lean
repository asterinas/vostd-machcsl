import M0.Runtime.Kspace.Table.Boot.Install.Leaf.Spec

/-! The PTE check and its second load see the same bytes. Only
replace_cur_entry spills to its own stack, preserving the request,
the level, the descriptor count and the encoding parameters. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Leaf
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear DirectMap
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

open PadIntegral (Read)

variable {exec : Bool}
variable {b : BootConfig} {s t u v w y z : State} {a word pa va : PAddr}
    {l : DirectMap.Page} {i : Nat} {n : BitVec 16} {f : Bytes}

theorem Located.mem (h : Located b s w y a l va pa word i n exec) : w.mem = s.mem := by
  obtain ⟨_,test,call⟩ := h.branch
  exact call.mem.trans test.mem

theorem Located.gp (h : Located b s w y a l va pa word i n exec) :
    w.regs.get 3 = s.regs.get 3 := by
  obtain ⟨_,test,call⟩ := h.branch
  exact call.gp.trans (test.keeps 3 (by decide))

theorem locateInput (h : Ready b s a l va pa word i n exec)
    (check : Check.Checked s u l i false) (call : SlotBranch u w) :
    Replace.Input w a callDepth l (Stack.addr cursorDepth + 48) va := by
  have same := call.mem.trans check.mem
  apply replaceInput call _ _ _ h.frame
  · rw [same]; exact h.guard
  · rw [same]; exact h.level
  · rw [same]; exact h.space

theorem located (p : Plan b) (h : Ready b s a l va pa word i n exec)
    (check : Check.Checked s u l i false) (call : SlotBranch u w)
    (visit : Visit w y l va i) : Located b s w y a l va pa word i n exec := by
  have edit := PTE.Return.visitWrites cursorRoom (by decide +kernel) visit
  have same := call.mem.trans check.mem
  have change : Writes s.mem y.mem (Replace.Pass.base callDepth) 72 := by
    rw [← same]
    exact edit
  have at3 : (Slot.pa b a 0 + 3).toNat = (Slot.pa b a 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (h.frame.paAligned p 0 (by decide)) (by decide)
  have low := Nat.le_trans (show (Replace.Pass.base callDepth).toNat + 72 ≤
    Input.Tail.apPA.toNat by decide +kernel) (h.frame.afterDataAt p 0 (by decide))
  have vacant := vacantInput call (locateInput h check call) visit
    (requestKeep h.request change (by decide +kernel)) h.frame
    (change.keep h.rank (.inl (by omega))) (change.keep h.count (.inl low))
  exact ⟨⟨u,check,call⟩,visit,vacant,h.isa.stack change (by decide +kernel),
    h.address,h.region,h.bound⟩

theorem Post.count (h : Post b s t a l va pa word i n exec) (p : Plan b) :
    Word t.mem (Slot.pa b a 0) 2 (n+1) := by
  obtain ⟨_,_,before,_,⟨_,⟨_,vacant,item⟩,encoded⟩,address⟩ := h.trace
  have high := before.input.vacant.request.frame.afterDataAt p 0 (by decide)
  have prior := item.writes.keep vacant.count (.inl (Nat.le_trans (by decide +kernel) high))
  obtain ⟨_,setup,count⟩ := vacant
  have copy := PTE.Return.copyAt cursorRoom setup count item encoded
  have result := PTE.Encode.preserves cursorRoom (by decide +kernel) item encoded prior
    (Nat.le_trans (by decide +kernel) high)
  exact address.writes.keep result (.inl (Nat.le_trans (by rw [copy]; decide +kernel) high))

end M0.Runtime.Kspace.Table.Boot.Install.Leaf
