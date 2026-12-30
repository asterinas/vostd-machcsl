import M0.Code.PoolBalanceImage
import M0.Code.PoolTransferImage
import M0.Runtime.Kspace.Pool.GlobalReturn.Spec

/-! The source pool has 32 orders and the destination has 18.
Locations and targets are taken from the linked instances of
balance_to, alloc_chunk and insert_chunk. -/
namespace M0.Runtime.Kspace.Pool.Transfer
open MachCSL M0.Early

def entry := KA.balanceToLocal
def callPC := rv_pc% KA.balanceToLocal [8]
def testPC := rv_pc% KA.balanceToLocal [14]
def successPC := rv_pc% KA.balanceToLocal [16]
def largePC := rv_pc% KA.balanceToLocal [19]
def shiftPC := rv_pc% KA.balanceToLocal [23]
def alignPC := rv_pc% KA.balanceToLocal [24]
def loopPC := rv_pc% KA.balanceToLocal [32]
def countPC := rv_pc% KA.balanceToLocal [37]
def addPC := rv_pc% KA.balanceToLocal [38]
def lastPC := rv_pc% KA.balanceToLocal [41]
def missPC := rv_pc% KA.balanceToLocal [42]
def recursePC := rv_pc% KA.balanceToLocal [44]
def predPC := rv_pc% KA.balanceToLocal [45]
def resumePC := rv_pc% KA.balanceToLocal [51]
def retryPC := rv_pc% KA.balanceToLocal [55]
def advancePC := rv_pc% KA.balanceToLocal [57]
def popPC := rv_pc% KA.balanceToLocal [59]
def tailPC := rv_pc% KA.balanceToLocal [68]
def restorePC := rv_pc% KA.balanceToLocal [71]

def push := rv_sites% KA.poolTransferSnapshot [entry,callPC]
def call := rv_sites% KA.poolTransferSnapshot [callPC,testPC]
def test := rv_sites% KA.poolTransferSnapshot [testPC,successPC]
def success := rv_sites% KA.poolTransferSnapshot [successPC,largePC]
def large := rv_sites% KA.poolTransferSnapshot [largePC,shiftPC]
def shiftRow := rv_row% KA.poolTransferSnapshot [shiftPC]
def align := rv_sites% KA.poolTransferSnapshot [alignPC,loopPC]
def loop := rv_sites% KA.poolTransferSnapshot [loopPC,countPC]
def countRow := rv_row% KA.poolTransferSnapshot [countPC]
def add := rv_sites% KA.poolTransferSnapshot [addPC,lastPC]
def last := rv_sites% KA.poolTransferSnapshot [lastPC,missPC]
def miss := rv_sites% KA.poolTransferSnapshot [missPC,recursePC]
def recurse := rv_sites% KA.poolTransferSnapshot [recursePC,predPC]
def pred := rv_sites% KA.poolTransferSnapshot [predPC,resumePC]
def resume := rv_sites% KA.poolTransferSnapshot [resumePC,retryPC]
def retry := rv_sites% KA.poolTransferSnapshot [retryPC,advancePC]
def advance := rv_sites% KA.poolTransferSnapshot [advancePC,popPC]
def pop := rv_sites% KA.poolTransferSnapshot [popPC,tailPC]
def tail := rv_sites% KA.poolTransferSnapshot [tailPC,restorePC]
def restore := rv_sites% KA.poolTransferSnapshot [restorePC,rv_pc% KA.balanceToLocal [81]]

def startSites := push ++ call
def over := rv_sites% KA.poolGlobalSnapshot
  [GlobalCall.exitPC,rv_pc% KA.globalAllocChunk [143]]
def rejectSites := (GlobalCall.prologue ++ GlobalCall.check) ++ over ++ GlobalReturn.sites false
def nextSites := (test ++ miss) ++ (recurse ++ pred)
def descentSites := startSites ++ rejectSites ++ nextSites
def descentRows := code descentSites

def rows := code (startSites ++ test ++ success ++ large) ++ [(shiftPC,shiftRow)] ++
  code (align ++ loop) ++ [(countPC,countRow)] ++
  code (add ++ last ++ miss ++ recurse ++ pred ++ resume ++ retry ++ advance ++ pop ++ tail ++ restore)

theorem size : rows.length = 81 ∧ (rows.map Prod.fst).Nodup := by decide +kernel
theorem descentSize : descentRows.length = 60 ∧ (descentRows.map Prod.fst).Nodup := by
  decide +kernel

end M0.Runtime.Kspace.Pool.Transfer
