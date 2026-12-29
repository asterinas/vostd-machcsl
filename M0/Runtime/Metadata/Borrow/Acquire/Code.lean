import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Guard.Code

/-! The uncontended first borrow. The lock retry loop and the branch for
an already initialized boot page table are outside these snapshots. -/
namespace M0.Runtime.Metadata.Borrow.Acquire
open MachCSL LeanRV64D M0.Early M0.Bare

open private M0.Runtime.Atomic.statusBranch from M0.Runtime.Atomic

def amoPC := guardReturn + 14
def checkPC := guardReturn + 38
def initPC := guardReturn + 228

def table : PAddr := KA.bootTable - 8
def lockPA := physical (table + 8)
def tagPA := physical (table + 16)

def setup : List Site := rv_sites% KA.metadataSnapshot [guardReturn,amoPC]
def amoRow : Row := rv_row% KA.metadataSnapshot [amoPC]

def acquire : Atomic.Update where
  pc := amoPC
  rows := [(amoPC,amoRow)]
  target := amoPC+4
  pa := lockPA
  width := 4
  old := 0
  new := 1
  accept r := r.get 10 == table+8 && r.get 11 == 1
  updated r := r.set 12 0

def test : List Site := rv_sites% KA.metadataSnapshot [amoPC+4,guardReturn+24]

private def loadStatus : Row := rv_row% KA.metadataSnapshot [checkPC]
private def maskStatus : Row := rv_row% KA.metadataSnapshot [checkPC+4]
private def branchStatus : Row := rv_row% KA.metadataSnapshot [checkPC+6]

/-- Keep the ELF decoder independent of the proof carried by Replay.Piece. -/
def statusCode := [(checkPC,loadStatus),(checkPC+4,maskStatus),(checkPC+6,branchStatus)]

def status : Replay.Piece :=
  M0.Runtime.Atomic.statusBranch checkPC 10 .BNE 0x8e loadStatus maskStatus branchStatus

def inspect : List Site := rv_sites% KA.metadataSnapshot [checkPC+8,checkPC+42]
def rows := Early.code setup ++ acquire.rows ++ Early.code test ++ statusCode ++ Early.code inspect

theorem size : rows.length = 21 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Acquire
