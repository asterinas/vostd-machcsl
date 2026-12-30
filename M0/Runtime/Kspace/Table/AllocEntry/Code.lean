import M0.Code.TableAllocEntryImage
import M0.Code.TableLoopImage
import M0.Code.TableImage
import M0.Code.TableGuardImage
import M0.Runtime.Kspace.Next.Code
import M0.Runtime.Metadata.Borrow.Encode.Code

/-! The non-leaf path in Entry::alloc_if_none. The child is obtained
from the same allocator as the root. Each linked call has a separate
continuation, so allocation and publication can be verified separately. -/
namespace M0.Runtime.Kspace.Table.AllocEntry
open MachCSL M0.Early Metadata.Borrow

def entry := KA.tableAllocEntry
def argsPC := rv_pc% KA.tableAllocEntry [10]
def levelPC := rv_pc% KA.tableAllocEntry [13]
def checkPC := rv_pc% KA.tableAllocEntry [14]
def presentPC := rv_pc% KA.tableAllocEntry [17]
def allocatePC := rv_pc% KA.tableAllocEntry [20]
def dispatchPC := rv_pc% KA.tableAllocEntry [22]
def allocReturn := rv_pc% KA.tableAllocEntry [30]
def claimReturn := rv_pc% KA.tableAllocEntry [39]
def clearReturn := rv_pc% KA.tableAllocEntry [51]
def lockReturn := rv_pc% KA.tableAllocEntry [64]
def childPC := rv_pc% KA.tableAllocEntry [65]
def packPC := rv_pc% KA.tableAllocEntry [66]
def reprReturn := rv_pc% KA.tableAllocEntry [73]
def storePC := rv_pc% KA.tableAllocEntry [82]
def againPC := rv_pc% KA.tableAllocEntry [83]
def countPC := rv_pc% KA.tableAllocEntry [84]
def incPC := rv_pc% KA.tableAllocEntry [85]
def publishPC := rv_pc% KA.tableAllocEntry [86]
def donePC := rv_pc% KA.tableAllocEntry [87]
def leavePC := rv_pc% KA.tableAllocEntry [88]
def restorePC := rv_pc% KA.tableAllocEntry [90]
def past := rv_pc% KA.tableAllocEntry [101]

def prologue := rv_sites% KA.tableAllocEntrySnapshot [entry,argsPC]
def args := rv_sites% KA.tableAllocEntrySnapshot [argsPC,levelPC]
def level := rv_row% KA.tableAllocEntrySnapshot [levelPC]
def check := rv_sites% KA.tableAllocEntrySnapshot [checkPC,presentPC]
def present := rv_sites% KA.tableAllocEntrySnapshot [presentPC,allocatePC]
def allocate := rv_sites% KA.tableAllocEntrySnapshot [allocatePC,allocReturn]
def claim := rv_sites% KA.tableAllocEntrySnapshot [allocReturn,claimReturn]
def clear := rv_sites% KA.tableAllocEntrySnapshot [claimReturn,clearReturn]
def lock := rv_sites% KA.tableAllocEntrySnapshot [clearReturn,lockReturn]
def save := rv_sites% KA.tableAllocEntrySnapshot [lockReturn,childPC]
def child := rv_row% KA.tableAllocEntrySnapshot [childPC]
def pack := rv_sites% KA.tableAllocEntrySnapshot [packPC,reprReturn]
def prepare := rv_sites% KA.tableAllocEntrySnapshot [reprReturn,storePC]
def store := rv_row% KA.tableAllocEntrySnapshot [storePC]
def again := rv_sites% KA.tableAllocEntrySnapshot [againPC,countPC]
def count := rv_row% KA.tableAllocEntrySnapshot [countPC]
def inc := rv_sites% KA.tableAllocEntrySnapshot [incPC,publishPC]
def publish := rv_row% KA.tableAllocEntrySnapshot [publishPC]
def done := rv_sites% KA.tableAllocEntrySnapshot [donePC,leavePC]
def leave := rv_sites% KA.tableAllocEntrySnapshot [leavePC,restorePC]
def restore := rv_sites% KA.tableAllocEntrySnapshot [restorePC,past]

def prefixRows := code (prologue ++ args) ++ [(levelPC,level)]
def startRows := prefixRows ++ code (check ++ present ++ allocate)
def fillRows := code save ++ [(childPC,child)] ++ code pack
def installRows := code prepare ++ [(storePC,store)] ++ code again ++ [(countPC,count)] ++
  code inc ++ [(publishPC,publish)] ++ code done
def leaveRows := code (leave ++ restore)
def rows := startRows ++ code claim ++ code clear ++ code lock ++ fillRows ++ installRows ++ leaveRows

theorem size : rows.length = 101 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Table.AllocEntry
