import M0.Runtime.Kspace.Table.Lock.Code

/-! Symbolic execution between LR.W.AQ and SC.W. The retry invariant
permits any values in x5 and x17, including a failed SC status. -/
namespace M0.Runtime.Kspace.Table.Lock
open MachCSL LeanRV64D M0.Bare M0.Mapped

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {va pa : PAddr} {x : BitVec 32}

theorem masked (clear : x &&& 255 = 0) : x.signExtend 64 &&& 255 = 0 := by
  have eq := congrArg (BitVec.signExtend 64) clear
  rw [BitVec.signExtend_and] at eq
  exact eq

theorem toggle {y : PAddr} (clear : y &&& 255 = 0) : (y ^^^ 1) &&& 255 = 1 := by
  have dist : (y ^^^ 1) &&& 255 = (y &&& 255) ^^^ ((1 : PAddr) &&& 255) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor]
    cases (255 : PAddr).getLsbD j <;> simp
  rw [dist,clear,show (0 : PAddr) = 0#64 by rfl,BitVec.zero_xor]
  rfl

theorem payload (x : BitVec 32) :
    (x.signExtend 64 ^^^ 1).extractLsb' 0 32 = x ^^^ 1 := by
  rw [BitVec.extractLsb'_xor]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have top : i < 64 := by omega
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,Nat.zero_add,
    BitVec.getLsbD_signExtend,top,ite_true]

theorem compare (av : va.toNat % 4 = 0) (ap : pa.toNat % 4 = 0) (r : RegMap)
    (clear : x &&& 255 = 0) :
    (exchange va pa av ap).compareOK ((r.set 16 255).set 15 1) x (x.signExtend 64 ^^^ 1) := by
  intro u v
  let q := (r.set 16 255).set 15 1
  let a := ((q.set 17 u).set 5 v).set 17 (x.signExtend 64)
  let e := exchange va pa av ap
  have split :
      Mapped.run (e.lr.npc e.start) ⟨a,[]⟩ e.middle =
        Mapped.run (rv_pc% KA.rootLock [10]) ⟨a.set 5 (applyWord (· &&& ·) (x.signExtend 64) 255),[]⟩
          (e.middle.drop 1) := by rfl
  rw [applyWord_eq,masked clear] at split
  let y := applyWord (· ^^^ ·) (x.signExtend 64) 1
  let m := applyWord (· &&& ·) y 255
  have finish :
      Mapped.run (rv_pc% KA.rootLock [10]) ⟨a.set 5 0,[]⟩ (e.middle.drop 1) =
        some (scPC,⟨((((a.set 5 0).set 5 y).set 5 m).set 5
          (applyWord (· ^^^ ·) (x.signExtend 64) m)),[]⟩) := by rfl
  have h : m = 1 := by
    simp only [m,y,applyWord_eq]
    exact toggle (masked clear)
  rw [h,applyWord_eq] at finish
  have exec := split.trans finish
  have eq : a.set 5 (x.signExtend 64 ^^^ 1) = (q.set 17 (x.signExtend 64)).set 5 (x.signExtend 64 ^^^ 1) := by
    unfold a
    rw [RegMap.set_comm _ 5 17 _ _ (by decide),RegMap.set_set_same,RegMap.set_set_same]
  simp only [RegMap.set_set_same,eq] at exec
  exact exec

end M0.Runtime.Kspace.Table.Lock
