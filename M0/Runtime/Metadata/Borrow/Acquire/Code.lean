import M0.Runtime.Metadata.Borrow.Guard.Code

/-! The uncontended first borrow. The lock retry loop and the branch for
an already initialized boot page table are outside these snapshots. -/
namespace M0.Runtime.Metadata.Borrow.Acquire
open MachCSL LeanRV64D M0.Early M0.Bare

open private M0.Runtime.Atomic.statusBranch from M0.Runtime.Atomic

def amoPC := guardReturn + 14
def checkPC := guardReturn + 38
def initPC := guardReturn + 228

def table : PAddr := 0xffffffff8028c150
def lockPA := physical (table + 8)
def tagPA := physical (table + 16)

def snapshot : Binary.Snapshot :=
  [⟨guardReturn.toNat,26,0x000fca010ff6761344b5262f4585008905136a45091300036517⟩,
   ⟨checkPC.toNat,44,0x3483c95901093503ed410005450395328e0dd406061392c585930003661700036597850ee559890910002573⟩]

def setup : List Site := rv_sites% snapshot [guardReturn,amoPC]
def amoRow : Row := rv_row% snapshot [amoPC]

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

def test : List Site := rv_sites% snapshot [amoPC+4,guardReturn+24]

private def loadStatus : Row := rv_row% snapshot [checkPC]
private def maskStatus : Row := rv_row% snapshot [checkPC+4]
private def branchStatus : Row := rv_row% snapshot [checkPC+6]

/-- Keep the ELF decoder independent of the proof carried by Replay.Piece. -/
def statusCode := [(checkPC,loadStatus),(checkPC+4,maskStatus),(checkPC+6,branchStatus)]

def status : Replay.Piece :=
  M0.Runtime.Atomic.statusBranch checkPC 10 .BNE 0x8e loadStatus maskStatus branchStatus

def inspect : List Site := rv_sites% snapshot [checkPC+8,checkPC+42]
def rows := Early.code setup ++ acquire.rows ++ Early.code test ++ statusCode ++ Early.code inspect

theorem size : rows.length = 21 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Acquire
