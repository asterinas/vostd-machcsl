import M0.Runtime.Kspace.Pool.Finish.Pop
import M0.Runtime.FrameAllocator.Enlist.Read

/-! Link the actual indirect callback and both dynamic descriptor
accesses. The translation resource, caller stack pointer and return
PC are parameters of the function contract. -/
namespace M0.Runtime.Kspace.Pool.Finish.Drop
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s : State} {a sp ret : PAddr} [Board] [BootWindow]
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b)
    (ref : Claim.Dynamic cpu cfg K (Slot.va a 5) (Slot.pa b a 5))
    (vtable : Claim.Dynamic cpu cfg K (Slot.va a 6) (Slot.pa b a 6))

include hc bank access p ref vtable

theorem run (h : Ready b s a sp ret) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows ret (t.own cpu) ∧
      Post b s t a sp := by
  have start := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (pushRun h)
  have table := (spillsEdit h.layout s a).keep h.table
    (.inl (before h.layout p h.frame 6 (by decide)))
  have read := Enlist.load cpu hc access (s := pushed s a sp) vtable
    tablePC tableRow 8 9 48 Enlist.table rfl table
  have call := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (callbackRun h)
  have room : Has (released s a sp).mem (Slot.pa b a 5) 8 := by
    change Has (sent s a sp).mem _ _
    rw [sentMem]
    exact (footprint h.layout s a).has ⟨_,h.ref⟩
  have write := Fill.store cpu hc access (s := released s a sp)
    ref writePC writeRow 8 10 40 (-1) rfl rfl room
  have finish := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (popRun p h)
  exact ⟨_,((start.append read).append call).append (write.append finish),postOf p h⟩

theorem valid (h : Ready b s a sp ret) :
    (contract (GF := GF) cpu b s a sp ret).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := run cpu hc bank access p ref vtable h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Finish.Drop
