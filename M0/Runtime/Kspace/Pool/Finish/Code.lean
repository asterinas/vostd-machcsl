import M0.Code.PoolGlobalImage
import M0.Code.PoolFinishImage
import M0.Runtime.Early.EarlyDecode

/-! Both successful global allocation paths debit the requested
size and call MetaSlot::drop_last_in_place on the selected head. -/
namespace M0.Runtime.Kspace.Pool.Finish
open MachCSL M0.Bare M0.Early

def exactPC := rv_pc% KA.globalAllocChunk [126]
def splitPC := rv_pc% KA.globalAllocChunk [128]
def entry (split : Bool) := if split then splitPC else exactPC
def debitPC := rv_pc% KA.globalAllocChunk [129]
def shiftPC := rv_pc% KA.globalAllocChunk [131]
def sumPC := rv_pc% KA.globalAllocChunk [132]
def clearPC := rv_pc% KA.globalAllocChunk [135]
def callPC := rv_pc% KA.globalAllocChunk [136]
def exitPC := rv_pc% KA.globalAllocChunk [139]

def exactPath := rv_sites% KA.poolFinishSnapshot [exactPC,splitPC]
def splitPath := rv_sites% KA.poolFinishSnapshot [splitPC,debitPC]
def readTotal := rv_sites% KA.poolFinishSnapshot [debitPC,shiftPC]
def shiftRow := rv_row% KA.poolFinishSnapshot [shiftPC]
def commit := rv_sites% KA.poolFinishSnapshot [sumPC,clearPC]
def clearRow := rv_row% KA.poolFinishSnapshot [clearPC]
def call := rv_sites% KA.poolFinishSnapshot [callPC,exitPC]
def debitRows := code readTotal ++ [(shiftPC,shiftRow)] ++ code commit
def callRows := [(clearPC,clearRow)] ++ code call

namespace Drop

def entry := KA.dropLast
def tablePC := rv_pc% KA.dropLast [6]
def offsetPC := rv_pc% KA.dropLast [7]
def dispatchPC := rv_pc% KA.dropLast [11]
def rangePC := rv_pc% KA.dropLast [12]
def invokePC := rv_pc% KA.dropLast [20]
def resumePC := rv_pc% KA.dropLast [21]
def releasePC := rv_pc% KA.dropLast [25]
def writePC := rv_pc% KA.dropLast [27]
def popPC := rv_pc% KA.dropLast [28]
def push := rv_sites% KA.poolFinishSnapshot [entry,tablePC]
def tableRow := rv_row% KA.poolFinishSnapshot [tablePC]
def compute := rv_sites% KA.poolFinishSnapshot [offsetPC,dispatchPC]
def dispatch := rv_sites% KA.poolFinishSnapshot [dispatchPC,rangePC]
def range := rv_sites% KA.poolFinishSnapshot [rangePC,invokePC]
def invoke := rv_sites% KA.poolFinishSnapshot [invokePC,resumePC,KA.onDrop,rv_pc% KA.onDrop [1]]
def resume := rv_sites% KA.poolFinishSnapshot
  [resumePC,rv_pc% KA.dropLast [23],releasePC,writePC]
def writeRow := rv_row% KA.poolFinishSnapshot [writePC]
def pop := rv_sites% KA.poolFinishSnapshot [popPC,rv_pc% KA.dropLast [33]]
def pushRows := code push ++ [(tablePC,tableRow)]
def callback := compute ++ dispatch ++ range ++ invoke ++ resume
def popRows := [(writePC,writeRow)] ++ code pop
def rows := pushRows ++ code callback ++ popRows

end Drop

def rows := code (exactPath ++ splitPath) ++ debitRows ++ callRows ++ Drop.rows

theorem size : rows.length = 45 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Pool.Finish
