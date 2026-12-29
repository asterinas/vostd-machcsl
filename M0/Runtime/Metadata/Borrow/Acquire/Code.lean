import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Guard.Code

/-! The uncontended first borrow. The lock retry loop and the branch for
an already initialized boot page table are outside these snapshots. -/
namespace M0.Runtime.Metadata.Borrow.Acquire
open MachCSL LeanRV64D M0.Early M0.Bare

open private M0.Runtime.Atomic.statusBranch from M0.Runtime.Atomic

def amoPC := rv_next% guardReturn [4]
def checkPC := rv_next% guardReturn [11]
def initPC := rv_next% guardReturn [78]

def table : PAddr := KA.bootTable - 8
def lockPA := physical (table + 8)
def tagPA := physical (table + 16)

def setup : List Site := rv_sites% KA.metadataSnapshot [guardReturn,amoPC]
def amoRow : Row := rv_row% KA.metadataSnapshot [amoPC]

def acquire : Atomic.Update where
  pc := amoPC
  rows := [(amoPC,amoRow)]
  target := rv_next% amoPC [1]
  pa := lockPA
  width := 4
  old := 0
  new := 1
  accept r := r.get 10 == table+8 && r.get 11 == 1
  updated r := r.set 12 0

def test : List Site := rv_sites% KA.metadataSnapshot [rv_next% amoPC [1],rv_next% guardReturn [7]]

private def loadStatus : Row := rv_row% KA.metadataSnapshot [checkPC]
private def maskStatus : Row := rv_row% KA.metadataSnapshot [rv_next% checkPC [1]]
private def branchStatus : Row := rv_row% KA.metadataSnapshot [rv_next% checkPC [2]]

/-- Keep the ELF decoder independent of the proof carried by Replay.Piece. -/
def statusCode := [(checkPC,loadStatus),((rv_next% checkPC [1]),maskStatus),((rv_next% checkPC [2]),branchStatus)]

def status : Replay.Piece :=
  M0.Runtime.Atomic.statusBranch checkPC 10 .BNE 0x8e loadStatus maskStatus branchStatus

def inspect : List Site := rv_sites% KA.metadataSnapshot [rv_next% checkPC [3],rv_next% checkPC [14]]
def rows := Early.code setup ++ acquire.rows ++ Early.code test ++ statusCode ++ Early.code inspect

theorem size : rows.length = 21 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Acquire
