import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Code
import M0.Runtime.Atomic
import Batteries.Tactic.OpenPrivate

/-! Increment and decrement of the preemption count. The disabled
interrupts branch uses the same CSR rule as CPU initialization. -/
namespace M0.Runtime.Metadata.Borrow.Guard
open MachCSL LeanRV64D M0.Early M0.Bare

open private M0.Runtime.Atomic.statusBranch from M0.Runtime.Atomic

inductive Direction where
  | enter
  | leave

def releasePC := KA.decGuard
def pc : Direction → PAddr
  | .enter => guardPC
  | .leave => releasePC

def delta : Direction → BitVec 12
  | .enter => 1
  | .leave => 0xfff

def loadStatus : Row := rv_row% KA.metadataSnapshot [guardPC]
def maskStatus : Row := rv_row% KA.metadataSnapshot [rv_next% guardPC [1]]
def branchStatus : Row := rv_row% KA.metadataSnapshot [rv_next% guardPC [2]]

/-- Keep the ELF decoder independent of the proof carried by Replay.Piece. -/
def statusCode := [(guardPC,loadStatus),((rv_next% guardPC [1]),maskStatus),((rv_next% guardPC [2]),branchStatus)]

def status : Replay.Piece :=
  M0.Runtime.Atomic.statusBranch guardPC 10 .BNE 0x20 loadStatus maskStatus branchStatus

def releaseLoad : Row := rv_row% KA.metadataSnapshot [releasePC]
def releaseMask : Row := rv_row% KA.metadataSnapshot [rv_next% releasePC [1]]
def releaseBranch : Row := rv_row% KA.metadataSnapshot [rv_next% releasePC [2]]

def statusRows : Direction → Switch.Code
  | .enter => statusCode
  | .leave => [(releasePC,releaseLoad),((rv_next% releasePC [1]),releaseMask),((rv_next% releasePC [2]),releaseBranch)]

def bodyAt : Direction → List Site
  | .enter => rv_sites% KA.metadataSnapshot [rv_next% guardPC [3],rv_next% guardPC [14]]
  | .leave => rv_sites% KA.metadataSnapshot [rv_next% releasePC [3],rv_next% releasePC [14]]

def body := bodyAt .enter
def rowsAt (d : Direction) := statusRows d ++ Early.code (bodyAt d)
def rows := rowsAt .enter
def releaseRows := rowsAt .leave

theorem releaseSize : releaseRows.length = 14 ∧ (releaseRows.map Prod.fst).Nodup :=
  by decide +kernel

theorem size : rows.length = 14 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Guard
