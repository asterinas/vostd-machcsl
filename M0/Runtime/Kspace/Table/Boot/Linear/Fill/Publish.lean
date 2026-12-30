import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Claim

/-! Publish the encoded child at the first vacant 2 MiB slot, leaving
the preceding leaves intact. The allocator epilogue restores the live
caller and returns the descriptor of the still empty 4 KiB table. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap
open AllocEntry.Success (Packed)

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

def publishRows := AllocEntry.installRows ++ AllocEntry.leaveRows

theorem publishIncluded : publishRows ⊆ continuedRows := by
  intro row hit
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (reattachIncluded (List.mem_append_right _ hit))))

def linkedTable (b : BootConfig) (r : FreeRAM) (a word : PAddr) :=
  AllocEntry.Install.updated (table b word (slots b)) (slots b) (nestedPointer b r a)

theorem linkedSlot (b : BootConfig) (r : FreeRAM) (a word : PAddr) (k : Nat) :
    Table.Enter.selected (linkedTable b r a word) k =
      if k = slots b then nestedPointer b r a else Table.Enter.selected (table b word (slots b)) k := by
  rw [linkedTable,AllocEntry.Install.updated,← PTE.Write.updated,PTE.Write.selected]

structure Published (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a word : PAddr) : Prop where
  trace : ∃ w v t q, Lower img b s w r a word ∧
    Live img b (secondCall img w (newPage b r a)).mem r a word (slots b) ∧
    SecondTrace img b w v r a ∧ v.regs.get 3 = KA.cpuLocal ∧
    Packed b v t (nestedPage b r a) callDepth 2 ∧
    AllocEntry.Install.InputAt b t (newPage b r a) entrySP secondRef (slots b)
      (nestedPointer b r a) (BitVec.ofNat 16 (slots b)) ∧
    AllocEntry.Install.PostAt b t q (newPage b r a) entrySP secondRef
      (nestedPointer b r a) (BitVec.ofNat 16 (slots b)) ∧
    CallbackReturn w q (nestedPage b r a) ∧ Back q z (nestedPage b r a)

theorem Published.prepared (h : Published img b s z r a word) :
    ∃ t, Prepared img b s t r a word := by
  obtain ⟨w,v,t,_,deep,live,hit,gp,packed,input,_⟩ := h.trace
  exact ⟨t,⟨v,⟨gp,w,deep,live,hit⟩,packed⟩,input⟩

theorem Published.decoded (h : Published img b s z r a word) :
    (nestedPointer b r a <<< 2) &&& Borrow.Setup.ppnMask = nestedPage b r a := by
  obtain ⟨_,_,_,_,_,_,hit,_⟩ := h.trace
  obtain ⟨_,_,_,fresh,_,served⟩ := hit.pick
  exact (Encode.Fits.mapped fresh.2.1.mapped served.input.frame.aligned).decode

theorem Published.fields (h : Published img b s z r a word) :
    z.regs.get 10 = 1 ∧ z.regs.get 11 = Slot.va (nestedPage b r a) 0 ∧
    z.regs.get 2 = entrySP ∧ z.regs.get 3 = KA.cpuLocal ∧ Walk.StackSpace z.mem ∧
    (∃ w, Lower img b s w r a word ∧ AllocEntry.Restored w.regs z.regs) ∧
    Report.Word z.mem (Slot.pa b (newPage b r a) 0) 2 (BitVec.ofNat 16 (slots b + 1)) ∧
    Report.Word z.mem (physical (entrySP+8)) 8 (nestedPointer b r a) := by
  obtain ⟨w,_,_,_,deep,_,_,_,_,_,store,done,back⟩ := h.trace
  rw [back.mem,← (AllocEntry.Install.advance (bound b)).1]
  exact ⟨back.tag,back.value,back.stack,back.gp,done.space,⟨w,deep,back.caller done.ready⟩,
    store.count,store.copy⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem publish (h : Prepared img b s t r a word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.reprReturn
      iprop(t.own cpu ∗ block (newPage b r a) 4096 (table b word (slots b)))
      publishRows Vacancy.resumePC
      iprop(∃ z : State, ⌜Published img b s z r a word⌝ ∗ z.own cpu ∗
        block (newPage b r a) 4096 (linkedTable b r a word)) := by
  obtain ⟨v,taken,packed⟩ := h.trace
  obtain ⟨w,deep,live,hit⟩ := taken.trace
  obtain ⟨_,_,_,_,diff,served⟩ := hit.pick
  obtain ⟨q,store,out⟩ := AllocEntry.Install.runAt (rsw := rsw) cpu hc image p cov ram
    h.input (table b word (slots b))
  have done := callbackReturn p deep.indirect.stack deep.space served packed h.input.valid diff out
  obtain ⟨j,leave,back⟩ := Back.run cpu hc image (Tree.access cpu hc b rsw)
    done.ready deep.fields.1 deep.gp done.tag done.value
  apply (store.append (leave.frame _)).consequence .rfl
  iintro H
  iexists j
  unfold linkedTable
  iframe H
  ipureintro
  exact ⟨w,v,t,q,deep,live,hit,taken.gp,packed,h.input,out,done,back⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
