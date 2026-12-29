import M0.Boot.PostFdt.PostFdtExchange
import M0.Code.InitImage

/-! The logger uses a doubleword state. The nonzero branch following
LR cannot be taken on the owned zero state. The SC result and payload
use distinct registers. -/
namespace M0.Logger
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def statePA := KA.highPA KA.logState
def enterPC := rv_pc% KA.setLogger [3]
def storesPC := rv_pc% KA.setLogger [7]
def exchangeRows : Switch.Code := rv_code% KA.initSnapshot [(rv_pc% KA.setLogger [3]), (rv_pc% KA.setLogger [7])]

def ex : Exchange where
  start := enterPC
  lr := exchangeRows[0].2
  middle := [exchangeRows[1]]
  store := rv_pc% KA.setLogger [5]
  sc := exchangeRows[2].2
  back := exchangeRows[3].2
  src := 12
  old := 15
  tmp := 13
  payload := 14
  width := 8
  off := 8182
  va := KA.logState
  pa := statePA

def acquired (r : RegMap) := (r.set 15 0).set 13 0

theorem test (r : RegMap) : ex.midOK r := by
  intro x y
  let a := ((r.set 15 x).set 13 y).set 15 0
  have h : Mapped.run (ex.lr.npc ex.start) ⟨a, []⟩ ex.middle = some (ex.store, ⟨a, []⟩) := by
    unfold a; kernel_rfl
  have he : a = (r.set 15 0).set 13 y := by
    unfold a
    rw [RegMap.set_comm _ 13 15 _ _ (by decide), RegMap.set_set_same]
  exact h.trans (by rw [he]; rfl)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def flag (v : Addr) : IProp GF := bytesPointsTo statePA 8 (DFrac.own 1) v

theorem acquire (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (hp : r.get 12 = KA.logState) (hv : r.get 14 = 1) :
    path (GF := GF) cpu c enterPC iprop(gprFile cpu r ∗ flag 0)
      exchangeRows storesPC iprop(gprFile cpu (acquired r) ∗ flag 1) :=
  ex.acquire r cpu c hc hp (test r) (.inr ⟨by decide +kernel, hv⟩)

end M0.Logger
