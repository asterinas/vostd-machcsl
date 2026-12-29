import M0.Runtime.Init.KernelInit.Isa
import M0.Boot.PostFdt.PostFdtOnce

/-! The third Once initializer uses x16 for the loaded word and x17
for the SC result. A failed SC goes back through LR and rechecks the
word. The continuation only runs on success. -/
namespace M0.KernelInit.Isa
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

open M0.Rust.PostFdt

def exchangeRows : Switch.Code :=
  rv_code% KA.initSnapshot [(rv_pc% KA.isaSlow [5]), (rv_pc% KA.isaSlow [13])]

def ex : Exchange where
  start := acquirePC
  lr := exchangeRows[0].2
  middle := (exchangeRows.drop 1).take 5
  store := rv_pc% KA.isaSlow [11]
  sc := exchangeRows[6].2
  back := exchangeRows[7].2
  src := 13
  old := 16
  tmp := 17
  off := 8164
  va := flag
  pa := flagPA

theorem mask (r : RegMap) : ex.midOK ((r.set 14 255).set 15 1) := by
  intro x y
  let q := (r.set 14 255).set 15 1
  let a := ((q.set 16 x).set 17 y).set 16 0
  have h : Mapped.run (ex.lr.npc ex.start) ⟨a, []⟩ ex.middle =
      some (ex.store, ⟨(((a.set 17 0).set 17 1).set 17 1).set 17 1, []⟩) := by
    rfl
  simp only [RegMap.set_set_same] at h
  have hq : a.set 17 1 = (q.set 16 0).set 17 1 := by
    unfold a
    rw [RegMap.set_comm _ 17 16 _ _ (by decide), RegMap.set_set_same, RegMap.set_set_same]
  rw [hq] at h
  exact h

def acquired (r : RegMap) := (r.set 16 0).set 17 0

def testPC := rv_pc% KA.isaSlow [13]
def releaseSites : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.isaSlow [13]), (rv_pc% KA.isaSlow [15]),
    (rv_pc% KA.isaSlow [31]), (rv_pc% KA.isaSlow [39]),
    (rv_pc% KA.extensionInit [673]), (rv_pc% KA.extensionInit [674]),
    (rv_pc% KA.extensionInit [648]), (rv_pc% KA.extensionInit [663])]

def releaseRows := code releaseSites

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem acquire (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (hp : r.get 13 = flag) (hm : r.get 14 = 255) (ho : r.get 15 = 1) :
    path (GF := GF) cpu c acquirePC iprop(gprFile cpu r ∗ status flagPA 0)
      exchangeRows testPC iprop(gprFile cpu (acquired r) ∗ status flagPA 1) := by
  have h := mask r
  rw [set_known r _ _ hm, set_known r _ _ ho] at h
  exact ex.acquire r cpu c hc hp h

end M0.KernelInit.Isa
