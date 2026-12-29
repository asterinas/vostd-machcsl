import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Immediate
import M0.Runtime.Metadata.ReturnMeta.Code
import M0.Runtime.AtomicAmo
import M0.Code.Project

/-! The call to frame::allocator::init takes ownership of the
early allocator under its lock and caches both consumed ranges. -/
namespace M0.Runtime.FrameAllocator.Take
open MachCSL M0.Early

def entry := Metadata.ReturnMeta.exitPC
def returnPC := rv_next% entry [4]
def callee := KA.frameAllocatorInit
def frameShift {width : Nat} := BitVec.signExtend width (rv_addi% KA.allocatorSnapshot [callee])
def basePC := rv_next% callee [14]
def lockPC := rv_next% callee [17]
def loaded := rv_next% lockPC [8]
def releasePC := rv_next% loaded [7]
def exitPC := rv_next% loaded [13]

def callerCode := rv_sites% KA.allocatorSnapshot [entry,returnPC]
def save := rv_sites% KA.allocatorSnapshot [callee,basePC]
def base := rv_sites% KA.allocatorSnapshot [basePC,lockPC]
def prologue := callerCode ++ save ++ base

def amo := rv_row% KA.allocatorSnapshot [lockPC]
def lock := Atomic.allocatorUpdate lockPC amo 12 10 11
def test := rv_sites% KA.allocatorSnapshot [rv_next% lockPC [1],rv_next% lockPC [4]]
def read := rv_sites% KA.allocatorSnapshot [loaded,releasePC]
def release := rv_sites% KA.allocatorSnapshot [releasePC,rv_next% releasePC [2]]
def cache := rv_sites% KA.allocatorSnapshot [rv_next% releasePC [2],exitPC]
def take := test ++ read ++ release ++ cache

def rows := Early.code prologue ++ lock.rows ++ Early.code take

theorem size : rows.length = 38 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Take
