import M0.Runtime.Metadata.Borrow.Tree.Token

/-! Translate a descriptor address using the owned Sv48 tree. Both
the original boot translations and the updated descriptor translations
remain available to the next instruction. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation Captured LeanRV64D M0.Mapped
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {b : BootConfig} {i : PAddr} {k : Nat}

theorem translate (cpu : CPU) (hc : Config (GF := GF) cfg) (rsw : Nat → BitVec 2)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (hi : i < Descriptor.pages b) (hk : k < 4096)
    (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (allow : KPerm.rw.allows acc = true) :
    transSpecA cpu cfg (token (GF := GF) cpu b rsw) (target b i + BitVec.ofNat 64 k) acc
      (pagePA b i + BitVec.ofNat 64 k) := by
  have geo := geometry p cov hi hk
  have prior := (loopBound p.valid).mp hi
  intro Φ
  unfold token withRSW PagingMode.bootDual
  iintro ⟨Hc,⟨%m,%content,%live,Hm,Hctx,Hhigh,Hlinear,%tlb,Htlb,%tr⟩,HΦ⟩
  obtain ⟨t,u,f,path⟩ := live.uniform.frames p cov prior
  obtain ⟨a,d,val⟩ := live.value i hi
  have slot := path.borrow (GF := GF) geo
  rw [live.uniform.mapped p cov prior,val] at slot
  unfold pathWords vpn at slot
  icases slot $$ Hm with ⟨⟨Hptr,Hleaf⟩,Hclose⟩
  have run := (mapping b i).translate .sv48 cpu (.own 1) cfg false (hardware t u f) hc.hok
    tlb _ geo.canonical acc hacc a d allow (path.valid p ram geo) (path.coherent p cov hi geo tr) Φ
  rw [show (mapping b i).ppn = ppn (pagePA b i) from rfl,geo.physical,
    show PagingMode.sv48.rootLevel = 3 from rfl] at run
  iapply run
  iframe Hc Hctx Hptr Hleaf Htlb
  iintro Hc Hctx Hptr %a' %d' %tlb' Hleaf Htlb %eff
  have updated := live.replace p cov hi path a' d'
  have tracked := path.filled hi geo tr eff
  iapply HΦ $$ Hc [Hctx Hhigh Hlinear Hptr Hleaf Htlb Hclose]
  iexists putValue t u f (target b i) ((mapping b i).word a' d'),
    setWord content i.toNat ((mapping b i).word a' d')
  isplitr
  · ipureintro
    exact updated
  isplitl [Hptr Hleaf Hclose]
  · iapply Hclose
    iframe Hptr Hleaf
  iframe Hctx Hhigh Hlinear
  iexists tlb'
  iframe Htlb
  ipureintro
  exact tracked

end M0.Runtime.Metadata.Borrow.Tree
