import M0.Runtime.Late.Rcu.Claim.Link
import M0.Boot.PostFdt.CompareExchange

/-! Factor the LR through a single owned word so an unsuccessful SC can retry. -/
namespace M0.Runtime.Late.Rcu.Claim
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1600000
set_option maxRecDepth 65536


def sc := rv_row% KA.rcuSnapshot [scPC]
def retry := rv_row% KA.rcuSnapshot [retryPC]

structure Location (va : PAddr) : Prop where
  data : KernelFields.containsVA va
  aligned : va.toNat % 4 = 0
  offset : (phys va).toNat % 4 = 0
  ram : kernelWindow.contains (phys va) 4

variable {va : PAddr} {v : BitVec 32} {r : RegMap}

def loop (l : Location va) : CAS where
  start := lrPC
  lr := lr
  middle := [(extractPC,extract),(testPC,test)] ++ prepare
  store := scPC
  sc := sc
  back := retry
  src := 11
  old := 13
  tmp := 14
  off := -22
  va := va
  pa := phys va
  valigned := l.aligned
  paligned := l.offset

def code := rows ++ [(scPC,sc),(retryPC,retry)]

structure Operands (r : RegMap) (va : PAddr) : Prop where
  addr : r.get 11 = va
  mask : r.get 10 = 255
  one : r.get 12 = 1

private def isolated (r : RegMap) (pa : PAddr) (v : BitVec 32) : State :=
  ⟨r,[⟨pa,4,nthByte (n := 4) v⟩]⟩

private theorem isolatedWord (r : RegMap) (pa : PAddr) (v : BitVec 32) :
    Report.Word (isolated r pa v).mem pa 4 v := by
  have word : Early.read (nthByte (n := 4) v) 0 4 = v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have e := Early.nth_read (nthByte (n := 4) v) 0 4 (i / 8) (by omega)
    have b := congrArg (fun x => x.getLsbD (i % 8)) e
    simp only [nthByte,BitVec.getLsbD_extractLsb',Nat.zero_add,
      Nat.mod_lt i (show 0 < 8 by decide),decide_true,Bool.true_and] at b
    simpa only [Nat.div_add_mod,Nat.add_comm (i % 8)] using b
  simp [Report.Word,Early.access,isolated,Span.covers,Span.set,Span.read,Span.offset,word]

private theorem restart (l : Location va) (r : RegMap) (v : BitVec 32) (x y : PAddr) :
    (preparedWord (isolated ((loop l).regs r x y) (phys va) v) v).regs =
      (loop l).regs r (v.signExtend 64) (candidate v) := by
  change ((((((r.set 13 x).set 14 y).set 13 _).set 14 _).set 14 _).set 14 _).set 14 _ =
    (r.set 13 _).set 14 _
  rw [RegMap.set_comm _ 14 13 _ _ (by decide)]
  simp only [RegMap.set_set_same]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}
    (hc : KernelResume.Switch.Configured (GF := GF) c root) (a : Access cpu c K)

include hc a

theorem attempt (l : Location va) (h : Operands r va) (cold : low v = 0) (x y : PAddr) :
    Binary.path phys K cpu c lrPC
      iprop(gprFile cpu ((loop l).regs r x y) ∗ (loop l).slot v) rows scPC
      iprop(gprFile cpu ((loop l).regs r (v.signExtend 64) (candidate v)) ∗ (loop l).slot v) := by
  have raw := toSC hc a.toAccess (s := isolated ((loop l).regs r x y) (phys va) v)
    (va := va) ⟨h.addr,h.mask,h.one,l.data,l.aligned,l.offset,l.ram,isolatedWord _ _ _⟩ cold
  have eq : (Span.mk (phys va) 4 (nthByte (n := 4) v)).own (GF := GF) = (loop l).slot v := rfl
  refine raw.consequence ?_ ?_
  · rw [State.own,isolated,Early.owns,Early.owns,eq]
    iintro ⟨Hr,Hw⟩
    iframe Hr Hw
  rw [State.own,restart]
  change iprop(gprFile cpu _ ∗ Early.owns [⟨phys va,4,nthByte (n := 4) v⟩]) ⊢ _
  rw [Early.owns,Early.owns,eq]
  iintro ⟨Hr,Hw,_⟩
  iframe Hr Hw

end M0.Runtime.Late.Rcu.Claim
