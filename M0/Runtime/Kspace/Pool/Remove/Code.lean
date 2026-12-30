import M0.Code.PoolGlobalImage
import M0.Code.PoolRemoveImage
import M0.Runtime.Early.EarlyDecode

/-! Nonempty global BuddySet bucket. The head never has a predecessor.
Only a bucket with a second node takes the move at instruction 34. -/
namespace M0.Runtime.Kspace.Pool.Remove
open MachCSL M0.Bare M0.Early

def entry := rv_pc% KA.globalAllocChunk [21]
def prevPC := rv_pc% KA.globalAllocChunk [25]
def nextPC := rv_pc% KA.globalAllocChunk [26]
def replacePC := rv_pc% KA.globalAllocChunk [27]
def onePC := rv_pc% KA.globalAllocChunk [30]
def morePC := rv_pc% KA.globalAllocChunk [34]
def shiftPC := rv_pc% KA.globalAllocChunk [35]
def backPC := rv_pc% KA.globalAllocChunk [36]
def firstPC := rv_pc% KA.globalAllocChunk [37]
def secondPC := rv_pc% KA.globalAllocChunk [38]
def countPC := rv_pc% KA.globalAllocChunk [39]
def tagPC := rv_pc% KA.globalAllocChunk [50]
def testPC := rv_pc% KA.globalAllocChunk [51]
def splitPC := rv_pc% KA.globalAllocChunk [53]
def exactPC := rv_pc% KA.globalAllocChunk [126]

def exitPC (req k : Nat) := if req = k then exactPC else splitPC

def header := rv_sites% KA.poolRemoveSnapshot [entry,prevPC]
def prevRow := rv_row% KA.poolRemoveSnapshot [prevPC]
def nextRow := rv_row% KA.poolRemoveSnapshot [nextPC]
def replaceHead := rv_sites% KA.poolRemoveSnapshot
  [replacePC,rv_pc% KA.globalAllocChunk [29],onePC,morePC]
def more := rv_sites% KA.poolRemoveSnapshot [morePC,shiftPC]
def shift := rv_sites% KA.poolRemoveSnapshot [shiftPC,backPC]
def backRow := rv_row% KA.poolRemoveSnapshot [backPC]
def firstRow := rv_row% KA.poolRemoveSnapshot [firstPC]
def secondRow := rv_row% KA.poolRemoveSnapshot [secondPC]
def count := rv_sites% KA.poolRemoveSnapshot [countPC,tagPC]
def tagRow := rv_row% KA.poolRemoveSnapshot [tagPC]
def test := rv_sites% KA.poolRemoveSnapshot [testPC,splitPC]

def headRows := code header ++ [(prevPC,prevRow),(nextPC,nextRow)] ++ code replaceHead
def backRows := code (more ++ shift) ++ [(backPC,backRow)]
def linkRows : Switch.Code := [(firstPC,firstRow),(secondPC,secondRow)]
def endRows := code count ++ [(tagPC,tagRow)] ++ code test
def rows := headRows ++ backRows ++ linkRows ++ endRows

theorem size : rows.length = 31 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Pool.Remove
