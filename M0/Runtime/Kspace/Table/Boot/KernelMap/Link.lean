import M0.Runtime.Kspace.Table.Boot.KernelMap.Proof

/-! Link the existing constructor and optimistic reads. Both page
blocks return unchanged, including every unused byte of the child. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DescriptorMap.Regions (kernelLength)
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u z : State} {a child : PAddr} {f : Bytes}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {bank : RamBank} (cpu : CPU)
    (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (ram : bank.Within machine.ram)
include hc image access ram

theorem run (h : Called s t)
    (root : Word t.mem (physical (Stack.addr cursorDepth)) 8 (Slot.va a 0))
    (aligned : a.toNat % 4096 = 0) (lookup : Cursor.Find.Lookup bank a child f 511)
    (mapped : Memset.Region bank child 4096) :
    ∃ z, Binary.path phys K cpu cfg KA.cursorNew
      iprop(t.own cpu ∗ block a 4096 f ∗ block child 4096 (fun _ => 0)) rows Cursor.Child.takePC
      iprop(z.own cpu ∗ block a 4096 f ∗ block child 4096 (fun _ => 0)) ∧
      Probed t z a child f := by
  have req := request h root aligned
  obtain ⟨u,first,out⟩ := Cursor.New.runAt cpu hc image access req
  have read := Cursor.Find.shared cpu hc image access ram (shared out) lookup
  obtain ⟨z,probe,last⟩ := Cursor.Child.run cpu hc image access ram false
    (childReady (f := f) out) mapped
  rw [slots.1] at probe last
  have enter := ((first.frame _).append read).frame (block child 4096 (fun _ => 0))
  have finish := probe.frame (block a 4096 f)
  refine ⟨z,?_,req,u,out,last⟩
  apply (enter.append (finish.consequence ?_ .rfl)).consequence
  all_goals
    first | iintro ⟨⟨Hs,Hq⟩,Hr⟩ | iintro ⟨Hs,Hr,Hq⟩
    iframe Hs Hq Hr

theorem valid (h : Called s t)
    (root : Word t.mem (physical (Stack.addr cursorDepth)) 8 (Slot.va a 0))
    (aligned : a.toNat % 4096 = 0) (lookup : Cursor.Find.Lookup bank a child f 511)
    (mapped : Memset.Region bank child 4096) :
    (contract (GF := GF) cpu t a child f).Valid phys K cpu cfg := by
  obtain ⟨z,path,out⟩ := run cpu hc image access ram h root aligned lookup mapped
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists z
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Boot.KernelMap
