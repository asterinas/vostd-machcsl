import M0.Runtime.Kspace.Table.Boot.KernelStart.Activate
import M0.Runtime.Kspace.Table.Boot.KernelResume.Switch.Link

/-! A complete construction switches to the permanent Sv48 root.
The pre-existing translation resources are framed through the CSR
instruction. No fetch after that instruction is implicit here. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

def finalPC (b : BootConfig) := if prepared b then KernelResume.Switch.fencePC else invokePC b

def finalConfig (b : BootConfig) (a : PAddr) (cfg : MConf) :=
  if prepared b then KernelResume.Switch.installed cfg (Tree.ppn a) else cfg

def activationRows := KernelResume.Activate.rows ++ KernelResume.Switch.rows

structure Completed (img : Image) (b : BootConfig) (s u : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word parent : PAddr) : Prop where
  trace : ∃ t, Reached img b s t r a x word parent ∧
    if prepared b then SatpReady b t u a else u = t

variable {b : BootConfig} {img : Image} {s t u : State} {r : FreeRAM}
    {a word parent : PAddr} {x : BitVec 32}

theorem Completed.active (h : Completed img b s u r a x word parent) (yes : prepared b = true) :
    ∃ t, Reached img b s t r a x word parent ∧ SatpReady b t u a := by
  simpa only [ite_eq_left yes] using h.trace

theorem Completed.pending (h : Completed img b s u r a x word parent) (no : prepared b = false) :
    Reached img b s u r a x word parent := by
  obtain ⟨t,prior,after⟩ := h.trace
  rw [no,ite_eq_right (by decide : ¬ false = true)] at after
  exact after.symm ▸ prior

theorem Completed.installed (h : Completed img b s u r a x word parent) (yes : prepared b = true)
    (cfg : MConf) :
    (finalConfig b a cfg).satp = PagingMode.sv48.satp (Tree.ppn a) ∧
    Report.Word u.mem (Slot.pa b a 5) 8 2 ∧ KernelResume.Fields u.mem (Slot.va a 0) := by
  obtain ⟨_,_,out⟩ := h.active yes
  rw [finalConfig,ite_eq_left yes]
  exact ⟨rfl,out.refs,out.toFields⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}

theorem activate (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram) (h : Reached img b s t r a x word parent) :
    KernelResume.Switch.changes cpu (Tree.token (GF := GF) cpu b rsw) cfg
      (finalConfig b a cfg) (referencePC b) (t.own cpu) activationRows (finalPC b)
      iprop(∃ u : State, ⌜Completed img b s u r a x word parent⌝ ∗ u.own cpu) := by
  unfold activationRows
  intro elf ok
  by_cases yes : prepared b = true
  · have path := h.prepareSatp (rsw := rsw) cpu hc image p cov ram yes
    have step := KernelResume.Switch.after (root := Tree.ppn a) (Post := fun u => SatpReady b t u a)
      cpu hc (Tree.access cpu hc b rsw) path (fun out => out.value) elf ok
    rw [finalConfig,finalPC,ite_eq_left yes,ite_eq_left yes]
    unfold Binary.resumeAt at step ⊢
    iintro ⟨Hw,Hc,Hclk,Hp,HT,Ht,HΦ⟩
    iapply step
    iframe Hw Hc Hclk Hp HT Ht
    iintro Hc Hclk Hp HT ⟨%u,%out,Hu⟩
    iapply HΦ $$ Hc Hclk Hp HT
    iexists u
    iframe Hu
    ipureintro
    exact ⟨t,h,by rw [ite_eq_left yes]; exact out⟩
  rw [finalConfig,finalPC,referencePC,ite_eq_right yes,ite_eq_right yes,ite_eq_right yes]
  unfold Binary.resumeAt
  iintro ⟨_,Hc,Hclk,Hp,HT,Ht,HΦ⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists t
  iframe Ht
  ipureintro
  exact ⟨t,h,by rw [ite_eq_right yes]⟩

end M0.Runtime.Kspace.Table.Boot.KernelStart
