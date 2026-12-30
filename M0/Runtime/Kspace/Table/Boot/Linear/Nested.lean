import M0.Runtime.Kspace.Table.Boot.Linear.Second

/-! The next cached frame is allocated from the pool left by the
first descent. The live level-two descriptor supplies the zero child
count, and the caller supplies the reference into the new guard. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap
open AllocEntry.Success (Packed)

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {t v z w y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

def nestedPage (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  (result b r a).cache.pending.tail.headD 0

def nestedPointer (b : BootConfig) (r : FreeRAM) (a : PAddr) := Encode.encoded (nestedPage b r a) 0

def nestedTable (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  AllocEntry.Install.updated (fun _ => 0) 0 (nestedPointer b r a)

theorem SecondTrace.pick (h : SecondTrace img b w v r a) :
    ∃ xs, (result b r a).cache.pending.tail = nestedPage b r a :: xs ∧ xs.length = 5 ∧
      Cached.Fresh b a (secondPool b r a) (nestedPage b r a) ∧ nestedPage b r a ≠ newPage b r a ∧
      Served b (dispatched img w (newPage b r a) secondRef 2) v callDepth xs.reverse
        (nestedPage b r a) (afterFirst b r a) 2 := by
  obtain ⟨child,xs,eq,len,fresh,apart,out⟩ := h
  rw [show nestedPage b r a = child by rw [nestedPage,eq]; rfl]
  refine ⟨xs,eq,len,fresh,?_,out⟩
  intro same
  rw [same] at apart
  unfold M0.apart at apart
  omega

theorem Second.pick (h : Second img b w v r a word) :
    ∃ xs, (result b r a).cache.pending.tail = nestedPage b r a :: xs ∧ xs.length = 5 ∧
      Cached.Fresh b a (secondPool b r a) (nestedPage b r a) ∧ nestedPage b r a ≠ newPage b r a ∧
      Served b (dispatched img w (newPage b r a) secondRef 2) v callDepth xs.reverse
        (nestedPage b r a) (afterFirst b r a) 2 :=
  h.trace.pick

theorem Second.input [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (h : Second img b w v r a word) (p : Plan b)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third)
    (deep : Deeper b z w (newPage b r a))
    (packed : Packed b v y (nestedPage b r a) callDepth 2) :
    owns (GF := GF) y.mem ⊢ ⌜AllocEntry.Install.InputAt b y (newPage b r a) entrySP
      secondRef 0 (nestedPointer b r a) 0 ∧
      Report.Word y.mem (Slot.pa b (newPage b r a) 0 + 3) 1 2⌝ := by
  obtain ⟨_,_,_,_,diff,out⟩ := h.pick
  have parent := h.before.child
  have keep := callbackKeep p out packed parent.frame diff
  have data := keep.keep parent.data (.inr (.inl ⟨Nat.le_refl _,by omega⟩))
  have byte := Segment.subword (GF := GF) (i := 3) data
    (Slot.fieldNat (i := 3) (parent.frame.paAligned p 0 (by decide)) (by decide)) (by decide)
  obtain ⟨_,_,_,_,_,_,_,idx⟩ := deep.fields
  iintro Hm
  ihave %count := Table.Lock.half (GF := GF) data $$ Hm
  ihave %level := byte $$ Hm
  ipureintro
  exact ⟨callbackInput out packed keep parent.frame deep.region count (deep.descriptor post.ptr)
    idx deep.space (by decide) (by decide +kernel) (by decide +kernel),level⟩

structure Reattached (img : Image) (b : BootConfig) (w j : State) (r : FreeRAM)
    (a word : PAddr) : Prop where
  trace : ∃ v y q, Second img b w v r a word ∧ Packed b v y (nestedPage b r a) callDepth 2 ∧
    AllocEntry.Install.PostAt b y q (newPage b r a) entrySP secondRef (nestedPointer b r a) 0 ∧
    CallbackReturn w q (nestedPage b r a) ∧ Back q j (nestedPage b r a)
  midLevel : Report.Word j.mem (Slot.pa b (newPage b r a) 0 + 3) 1 2
  midRegion : Memset.Region b.ram (newPage b r a) 4096

theorem Reattached.fields (h : Reattached img b w y r a word) :
    y.regs.get 10 = 1 ∧ y.regs.get 11 = Slot.va (nestedPage b r a) 0 ∧
    y.regs.get 2 = entrySP ∧ y.regs.get 3 = KA.cpuLocal ∧
    AllocEntry.Restored w.regs y.regs ∧ Walk.StackSpace y.mem ∧
    ((Table.Enter.selected (nestedTable b r a) 0 <<< 2) &&& Borrow.Setup.ppnMask) =
      nestedPage b r a ∧
    Report.Word y.mem (Slot.pa b (newPage b r a) 0) 2 1 ∧
    Report.Word y.mem (physical (entrySP+8)) 8 (nestedPointer b r a) := by
  obtain ⟨_,_,_,hit,_,store,done,back⟩ := h.trace
  obtain ⟨_,_,_,fresh,_,out⟩ := hit.pick
  rw [back.mem]
  refine ⟨back.tag,back.value,back.stack,back.gp,back.caller done.ready,done.space,?_,
    store.count,store.copy⟩
  rw [nestedTable,AllocEntry.Install.updated,← PTE.Write.updated,PTE.Write.selected,ite_eq_left rfl]
  exact (Encode.Fits.mapped fresh.2.1.mapped out.input.frame.aligned).decode

end M0.Runtime.Kspace.Table.Boot.Linear
