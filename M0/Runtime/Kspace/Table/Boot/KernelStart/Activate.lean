import M0.Runtime.Kspace.Table.Boot.KernelStart.Descriptors
import M0.Runtime.Kspace.Table.Boot.KernelResume.Activate.Link

/-! Link activation to the constructor. Cache allocation, descriptor writes,
publication and the return to the caller preserve the original reference.
The AMO therefore observes one, and cannot take the overflow branch. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {b : BootConfig} {img : Image} {s t : State} {r : FreeRAM}
    {a word parent : PAddr} {x : BitVec 32}

theorem Reached.refLookup (h : Reached img b s t r a x word parent) (yes : prepared b = true)
    (p : Plan b) (small : b.limit.toNat < 2^39) (region : DescriptorMap.Backed b)
    (size : DescriptorMap.width b = .base) :
    DescriptorLookup b r a word (t.regs.get 12) ∧
    (DescriptorMap.base b).toNat + ((t.regs.get 12).toNat - (Linear.Fill.descriptorStart b).toNat) =
      (Slot.pa b a 5).toNat := by
  have ref : t.regs.get 12 = Slot.va a 5 := by
    rw [(h.published yes).2.2.2.2,Slot.va,BitVec.add_zero]
    rfl
  rw [ref]
  exact h.descriptorCell yes p small region size (h.rootFrame yes) (by decide)

theorem Reached.refReady (h : Reached img b s t r a x word parent) (yes : prepared b = true)
    (p : Plan b) : KernelResume.Activate.Ready b t a 1 := by
  obtain ⟨_,unlocked,resumed⟩ := (h.done yes).1
  obtain ⟨_,released,post⟩ := resumed.trace
  obtain ⟨_,_,_,pub,_,out⟩ := released.trace
  have frame := h.rootFrame yes
  have high := frame.afterData p
  have prev := pub.keep (by constructor <;> decide +kernel) unlocked.refs
    (Nat.le_trans (by decide +kernel) high) (.inl (Nat.le_trans (by decide +kernel) high))
  have edit := out.writes
  rw [Guard.counter,pub.gp] at edit
  exact KernelResume.Activate.ready p post (by decide +kernel) frame
    (edit.keep prev (.inl (Nat.le_trans (by decide +kernel) high)))

/-- Immediately before the CSR write, the new reference has been
acquired, the root remains published and the link slot is intact. -/
structure SatpReady (b : BootConfig) (t u : State) (a : PAddr) : Prop
    extends KernelResume.Activate.Prepared b t u a 1, KernelResume.Fields u.mem (Slot.va a 0) where
  value : u.regs.get 10 = KernelResume.Activate.satp a
  zero : u.regs.get 11 = 0
  saved : PadIntegral.Read imageBank u.mem (KernelResume.slot KernelExit.callerSP) 8 KernelResume.backPC

theorem SatpReady.refs {u : State} (h : SatpReady b t u a) :
    Word u.mem (Slot.pa b a 5) 8 2 :=
  h.count

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}

theorem Reached.prepareSatp (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram) (h : Reached img b s t r a x word parent)
    (yes : prepared b = true) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (referencePC b)
      (t.own cpu) KernelResume.Activate.rows KernelResume.Activate.satpPC
      iprop(∃ u : State, ⌜SatpReady b t u a⌝ ∗ u.own cpu) := by
  rw [referencePC,ite_eq_left yes]
  have path := KernelResume.Activate.valid (rsw := rsw) cpu hc image p cov ram (h.refReady yes p)
  simp only [Binary.Contract.Valid,KernelResume.Activate.contract] at path
  have small : (1 : PAddr) < KernelResume.Activate.maximum := by decide +kernel
  rw [KernelResume.Activate.endpoint,ite_eq_left small] at path
  apply path.consequence .rfl
  iintro ⟨%u,%out,Hu⟩
  iexists u
  iframe Hu
  ipureintro
  obtain ⟨_,_,resumed⟩ := (h.done yes).1
  obtain ⟨_,_,post⟩ := resumed.trace
  have frame := h.rootFrame yes
  exact ⟨out,out.fields p frame post,(out.normal small).1,(out.normal small).2,
    out.saved p frame (by decide +kernel) post⟩

end M0.Runtime.Kspace.Table.Boot.KernelStart
