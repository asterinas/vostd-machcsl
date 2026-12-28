import M0.Runtime.Metadata.Borrow.Code
import M0.Runtime.Atomic
import Batteries.Tactic.OpenPrivate

/-! Preemption guard increment for the borrower's call. The disabled
interrupts branch uses the same CSR rule as CPU initialization. -/
namespace M0.Runtime.Metadata.Borrow.Guard
open MachCSL LeanRV64D M0.Early M0.Bare

open private M0.Runtime.Atomic.statusBranch from M0.Runtime.Atomic

def snapshot : Binary.Snapshot :=
  [⟨guardPC.toNat,40,0x45098082c10c0585410c95328e0d9ac60613438585930002461700023597850ee105890910002573⟩]

private def loadStatus : Row := rv_row% snapshot [guardPC]
private def maskStatus : Row := rv_row% snapshot [guardPC+4]
private def branchStatus : Row := rv_row% snapshot [guardPC+6]

/-- Keep the ELF decoder independent of the proof carried by Replay.Piece. -/
def statusCode := [(guardPC,loadStatus),(guardPC+4,maskStatus),(guardPC+6,branchStatus)]

def status : Replay.Piece :=
  M0.Runtime.Atomic.statusBranch guardPC 10 .BNE 0x20 loadStatus maskStatus branchStatus

def body : List Site := rv_sites% snapshot [guardPC+8,guardPC+0x26]
def rows := statusCode ++ Early.code body

theorem size : rows.length = 14 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Guard
