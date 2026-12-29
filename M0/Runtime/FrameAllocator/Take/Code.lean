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
def returnPC := entry + 12
def callee := KA.frameAllocatorInit
def frameShift {width : Nat} := BitVec.signExtend width (rv_addi% KA.allocatorSnapshot [callee])
def basePC := callee + 0x2e
def lockPC := callee + 0x38
def loaded := lockPC + 24
def releasePC := loaded + 20
def exitPC := loaded + 36

def callerCode := rv_sites% KA.allocatorSnapshot [entry,returnPC]
def save := rv_sites% KA.allocatorSnapshot [callee,basePC]
def base := rv_sites% KA.allocatorSnapshot [basePC,lockPC]
def prologue := callerCode ++ save ++ base

def amo := rv_row% KA.allocatorSnapshot [lockPC]
def lock := Atomic.allocatorUpdate lockPC amo 12 10 11
def test := rv_sites% KA.allocatorSnapshot [lockPC+4,lockPC+12]
def read := rv_sites% KA.allocatorSnapshot [loaded,releasePC]
def release := rv_sites% KA.allocatorSnapshot [releasePC,releasePC+8]
def cache := rv_sites% KA.allocatorSnapshot [releasePC+8,exitPC]
def take := test ++ read ++ release ++ cache

def rows := Early.code prologue ++ lock.rows ++ Early.code take

theorem size : rows.length = 38 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Take
