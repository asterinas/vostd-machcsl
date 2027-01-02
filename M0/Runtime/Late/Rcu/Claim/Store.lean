import M0.Runtime.Late.Rcu.Claim.Retry

/-! SC may fail spuriously. The retry loop retains exclusive ownership of the word. -/
namespace M0.Runtime.Late.Rcu.Claim
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}
    {s : State} {va : PAddr} {v : BitVec 32}

variable [BootWindow] {r : RegMap}
    (hc : KernelResume.Switch.Configured (GF := GF) c root) (a : Access cpu c K)

include hc a

theorem store (l : Location va) (h : Operands r va) (v : BitVec 32) :
    Binary.path phys K cpu c scPC
      iprop(gprFile cpu ((loop l).regs r (v.signExtend 64) (candidate v)) ∗ (loop l).slot v)
      [(scPC,sc)] retryPC iprop(∃ ok : Bool, (loop l).outcome r v (candidate v) cpu ok) := by
  have src : ((loop l).regs r (v.signExtend 64) (candidate v)).get 11 = va := (loop l).src_value r h.addr (v.signExtend 64) (candidate v)
  have st := execSpecF_scMapped cpu c false root hc.hok K a.token scPC retryPC
    14 11 14 (by decide) ((loop l).regs r (v.signExtend 64) (candidate v)) 4
    (Or.inl rfl) (phys va) v (by rw [src]; exact l.aligned)
    (BootWindow.ram l.ram) l.offset (by rw [src]; exact a.write _ l.data)
  have tmp : ((loop l).regs r (v.signExtend 64) (candidate v)).get 14 = candidate v :=
    (loop l).tmp_value r _ _
  have result (ok : Bool) :
      ((loop l).regs r (v.signExtend 64) (candidate v)).set 14 (if ok then 0 else 1) =
        (loop l).beforeBranch r v ok := by
    unfold CAS.regs
    change ((r.set 13 _).set 14 _).set 14 _ = _
    rw [RegMap.set_set_same]
    rfl
  rw [tmp] at st
  simp only [result] at st
  have f := Probe.placed scPC
  exact Binary.step hc.hok.1 hc.hmie hc.he (BootWindow.ram f.ram) f.aligned f.offset
    (a.fetch _ f.lo) (by rw [← f.linear]; exact a.fetch _ f.hi) st (Binary.done _ _ _ _)

theorem cycle (l : Location va) (h : Operands r va) (cold : low v = 0) :
    Binary.path phys K cpu c lrPC ((loop l).inv r v cpu) (rows ++ [(scPC,sc)]) retryPC
      iprop(∃ ok : Bool, (loop l).outcome r v (candidate v) cpu ok) := by
  intro img ok
  unfold CAS.inv
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨%x,%y,H⟩,HΦ⟩
  have hx := (attempt hc a l h cold x y).append (store hc a l h v)
  iapply (hx img ok)
  iframe Hw Hc Hclk Hp HT H HΦ

theorem update (l : Location va) (h : Operands r va) (cold : low v = 0) :
    Binary.path phys K cpu c lrPC iprop(gprFile cpu r ∗ (loop l).slot v)
      code exitPC iprop(gprFile cpu ((loop l).regs r (v.signExtend 64) 0) ∗
      (loop l).slot ((candidate v).extractLsb' 0 32)) := by
  have path := retryAt (i := retry) (pf := exitPC) (Q := (loop l).outcome r v (candidate v) cpu true)
    hc a.toAccess (Probe.placed retryPC) (cycle hc a l h cold)
    ((loop l).branch r v (candidate v) K cpu c)
  refine path.consequence ?_ ?_
  · unfold CAS.inv
    iintro H
    iexists (r (loop l).old), (r (loop l).tmp)
    rw [CAS.regs, RegMap.set_self, RegMap.set_self]
    iexact H
  · exact BI.entails_refl

end M0.Runtime.Late.Rcu.Claim
