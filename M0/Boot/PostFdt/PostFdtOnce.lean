import M0.Boot.PostFdt.PostFdtExchange
import M0.Boot.PostFdt.PostFdtRows

/-! Specialize the LR/SC retry proof to the two actual ELF instruction
sequences. The compressed version reverses the two final XOR operands. -/

namespace M0.Rust.PostFdt

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

private theorem collapse (r : RegMap) (d t : Reg) (x y : Addr) (ht : d ≠ t) :
    (((r.set d x).set t y).set d 0).set t 1 = (r.set d 0).set t 1 := by
  rw [RegMap.set_comm _ t d _ _ (Ne.symm ht), RegMap.set_set_same, RegMap.set_set_same]

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def fdtExchange : Exchange where
  start := (rv_pc% KA.fdtSlow [5])
  lr := exchangeRows[0].2
  middle := (exchangeRows.drop 1).take 5
  store := (rv_pc% KA.fdtSlow [11])
  sc := exchangeRows[6].2
  back := exchangeRows[7].2
  src := 13
  old := 15
  tmp := 16
  off := 8164
  va := (KA.deviceTree + 0x38)
  pa := oncePA

omit platform [CurCtx] in
private theorem fdtMask (r : RegMap) :
    fdtExchange.midOK ((r.set 12 255).set 14 1) := by
  intro x y
  let q := (r.set 12 255).set 14 1
  let a := ((q.set 15 x).set 16 y).set 15 0
  have h : run (fdtExchange.lr.npc fdtExchange.start) ⟨a, []⟩ fdtExchange.middle =
      some ((rv_pc% KA.fdtSlow [11]), ⟨(((a.set 16 0).set 16 1).set 16 1).set 16 1, []⟩) := by
    rfl
  simp only [RegMap.set_set_same] at h
  unfold a at h
  rw [collapse _ _ _ _ _ (by decide)] at h
  exact h

theorem fdtAcquire [BootWindow] (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hp : r.get 13 = (KA.deviceTree + 0x38)) (hm : r.get 12 = 255) (ho : r.get 14 = 1) :
    path (GF := GF) cpu c (rv_pc% KA.fdtSlow [5]) iprop(gprFile cpu r ∗ status oncePA 0)
      exchangeRows (rv_pc% KA.fdtSlow [13])
      iprop(gprFile cpu ((r.set 15 0).set 16 0) ∗ status oncePA 1) := by
  have h := fdtMask r
  have heq : (r.set 12 255).set 14 1 = r := by
    rw [← hm, ← ho, RegMap.get_ne _ _ (by decide), RegMap.get_ne _ _ (by decide),
      RegMap.set_self, RegMap.set_self]
  rw [heq] at h
  exact fdtExchange.acquire r cpu c hc hp h

def earlyExchange : Exchange where
  start := (rv_pc% KA.infoSlow [19])
  lr := exchange2Rows[0].2
  middle := (exchange2Rows.drop 1).take 5
  store := (rv_pc% KA.infoSlow [25])
  sc := exchange2Rows[6].2
  back := exchange2Rows[7].2
  src := 9
  old := 13
  tmp := 14
  off := 8170
  va := (KA.earlyInfo + 0x3070)
  pa := earlyPA

omit platform [CurCtx] in
private theorem earlyMask (r : RegMap) :
    earlyExchange.midOK ((r.set 10 255).set 12 1) := by
  intro x y
  let q := (r.set 10 255).set 12 1
  let a := ((q.set 13 x).set 14 y).set 13 0
  have h : run (earlyExchange.lr.npc earlyExchange.start) ⟨a, []⟩ earlyExchange.middle =
      some ((rv_pc% KA.infoSlow [25]), ⟨(((a.set 14 0).set 14 1).set 14 1).set 14 1, []⟩) := by
    rfl
  simp only [RegMap.set_set_same] at h
  unfold a at h
  rw [collapse _ _ _ _ _ (by decide)] at h
  exact h

theorem earlyAcquire [BootWindow] (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hp : r.get 9 = (KA.earlyInfo + 0x3070)) (hm : r.get 10 = 255) (ho : r.get 12 = 1) :
    path (GF := GF) cpu c (rv_pc% KA.infoSlow [19]) iprop(gprFile cpu r ∗ status earlyPA 0)
      exchange2Rows (rv_pc% KA.infoSlow [27])
      iprop(gprFile cpu ((r.set 13 0).set 14 0) ∗ status earlyPA 1) := by
  have h := earlyMask r
  have heq : (r.set 10 255).set 12 1 = r := by
    rw [← hm, ← ho, RegMap.get_ne _ _ (by decide), RegMap.get_ne _ _ (by decide),
      RegMap.set_self, RegMap.set_self]
  rw [heq] at h
  exact earlyExchange.acquire r cpu c hc hp h

end M0.Rust.PostFdt
