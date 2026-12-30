import M0.Runtime.Kspace.Table.Enter.Proof
import M0.Runtime.Kspace.Table.Lock.Spec
import M0.Runtime.Kspace.Table.Guard.Spec

/-! From the acquired root lock to alloc_if_none. Use the same body
for later indices. No allocation outcome is assumed at the call. -/
namespace M0.Runtime.Kspace.Table.Enter
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {a sp : PAddr} {s t : State} {i : Nat} {bank : RamBank}

theorem afterLock {u v : State} {pa : PAddr} {x y : BitVec 32}
    (clear : Clear.Isolated s u a) (guard : Guard.Post u v a x) (lock : Lock.Post v t pa y)
    (stack : s.regs.get 2 = sp) (layout : Layout sp) (space : Walk.StackSpace s.mem) :
    Ready t a sp := by
  refine ⟨(lock.keeps 2 (by decide)).trans (guard.stack.trans
      ((clear.keep 2 (by decide)).trans stack)),
    lock.frame.trans guard.frame,(lock.keeps 18 (by decide)).trans
      ((guard.keeps 18 (by decide)).trans clear.delta),
    (lock.keeps 19 (by decide)).trans guard.one,layout,?_⟩
  intro q hit
  apply lock.writes.has
  apply guard.writes.has
  rw [clear.mem]
  exact space hit

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (covered : bank.Within machine.ram)

include hc image access covered

theorem iterate (h : Live s a sp i) (region : Memset.Region bank a 4096)
    (aligned : a.toNat % 4096 = 0) (hi : i < 512) (f : Bytes) :
    ∃ t, Binary.path phys K cpu cfg loopPC iprop(s.own cpu ∗ block a 4096 f)
      body exitPC iprop(t.own cpu ∗ block a 4096 f) ∧ Post s t a sp i (selected f i) := by
  have first := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (lookupRun h aligned)
  have load := readPath cpu hc access covered region hi s f
  have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (collectRun h (selected f i))
  exact ⟨_,((first.frame (block a 4096 f)).append load).append (last.frame (block a 4096 f)),
    collectPost h hi (selected f i)⟩

theorem run (h : Ready s a sp) (region : Memset.Region bank a 4096)
    (aligned : a.toNat % 4096 = 0) (f : Bytes) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f)
      rows exitPC iprop(t.own cpu ∗ block a 4096 f) ∧ Post s t a sp 256 (selected f 256) := by
  have init := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (setupRun h)
  obtain ⟨t,path,post⟩ := iterate cpu hc image access covered (setupLive h) region aligned
    (by decide) f
  exact ⟨t,(init.frame (block a 4096 f)).append path,post.first⟩

theorem valid (h : Ready s a sp) (region : Memset.Region bank a 4096)
    (aligned : a.toNat % 4096 = 0) (f : Bytes) :
    (contract (GF := GF) cpu s a sp f).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access covered h region aligned f
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Enter
