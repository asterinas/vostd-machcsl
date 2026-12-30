import M0.Code.PoolImage
import M0.Code.PoolLocalTakeImage
import M0.Runtime.Early.EarlyDecode

/-! Nonempty local BuddySet bucket. The head never has a predecessor.
Only a bucket with a second node takes the move at instruction 34. -/
namespace M0.Runtime.Kspace.Pool.Detach.Hart
open MachCSL M0.Bare M0.Early

def entry := rv_pc% KA.localAllocChunk [21]
def prevPC := rv_pc% KA.localAllocChunk [25]
def nextPC := rv_pc% KA.localAllocChunk [26]
def replacePC := rv_pc% KA.localAllocChunk [27]
def onePC := rv_pc% KA.localAllocChunk [30]
def morePC := rv_pc% KA.localAllocChunk [34]
def shiftPC := rv_pc% KA.localAllocChunk [35]
def backPC := rv_pc% KA.localAllocChunk [36]
def firstPC := rv_pc% KA.localAllocChunk [37]
def secondPC := rv_pc% KA.localAllocChunk [38]
def countPC := rv_pc% KA.localAllocChunk [39]
def tagPC := rv_pc% KA.localAllocChunk [50]
def testPC := rv_pc% KA.localAllocChunk [51]
def splitPC := rv_pc% KA.localAllocChunk [53]
def exactPC := rv_pc% KA.localAllocChunk [126]

def exitPC (req k : Nat) := if req = k then exactPC else splitPC

def header := rv_sites% KA.poolLocalTakeSnapshot [entry,prevPC]
def prevRow := rv_row% KA.poolLocalTakeSnapshot [prevPC]
def nextRow := rv_row% KA.poolLocalTakeSnapshot [nextPC]
def replaceHead := rv_sites% KA.poolLocalTakeSnapshot
  [replacePC,rv_pc% KA.localAllocChunk [29],onePC,morePC]
def more := rv_sites% KA.poolLocalTakeSnapshot [morePC,shiftPC]
def shift := rv_sites% KA.poolLocalTakeSnapshot [shiftPC,backPC]
def backRow := rv_row% KA.poolLocalTakeSnapshot [backPC]
def firstRow := rv_row% KA.poolLocalTakeSnapshot [firstPC]
def secondRow := rv_row% KA.poolLocalTakeSnapshot [secondPC]
def count := rv_sites% KA.poolLocalTakeSnapshot [countPC,tagPC]
def tagRow := rv_row% KA.poolLocalTakeSnapshot [tagPC]
def test := rv_sites% KA.poolLocalTakeSnapshot [testPC,splitPC]

def headRows := code header ++ [(prevPC,prevRow),(nextPC,nextRow)] ++ code replaceHead
def backRows := code (more ++ shift) ++ [(backPC,backRow)]
def linkRows : Switch.Code := [(firstPC,firstRow),(secondPC,secondRow)]
def endRows := code count ++ [(tagPC,tagRow)] ++ code test
def rows := headRows ++ backRows ++ linkRows ++ endRows

theorem size : rows.length = 31 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Pool.Detach.Hart
