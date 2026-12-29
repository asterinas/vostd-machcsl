import M0.Runtime.Metadata.ReturnMeta.Code
import M0.Runtime.AtomicAmo
import M0.Code.Project

/-! The call to frame::allocator::init takes ownership of the
early allocator under its lock and caches both consumed ranges. -/
namespace M0.Runtime.FrameAllocator.Take
open MachCSL M0.Early

def entry := Metadata.ReturnMeta.exitPC
def returnPC := entry + 12
def callee := entry + 0x13028
def basePC := callee + 0x2e
def lockPC := callee + 0x38
def loaded := lockPC + 24
def releasePC := loaded + 20
def exitPC := loaded + 36

def window : Binary.Snapshot :=
  [⟨entry.toNat,14,0x8522024080e70001309784ae842a⟩,
   ⟨callee.toNat,70,0x000fa039e6010ff6761344b5262f45859725051300023517efeef3eaf7e6fbe2ffde21613023215134232141382321313c2323213023229134232281382322113c23dc010113⟩,
   ⟨loaded.toNat,38,0x658dfc3af832f43ef036000500230310000f30b81663000534237d18791c7110691400853803⟩]

def callerCode := rv_sites% window [entry,returnPC]
def save := rv_sites% window [callee,basePC]
def base := rv_sites% window [basePC,lockPC]
def prologue := callerCode ++ save ++ base

def amo := rv_row% window [lockPC]
def lock := Atomic.allocatorUpdate lockPC amo 12 10 11
def test := rv_sites% window [lockPC+4,lockPC+12]
def read := rv_sites% window [loaded,releasePC]
def release := rv_sites% window [releasePC,releasePC+8]
def cache := rv_sites% window [releasePC+8,exitPC]
def take := test ++ read ++ release ++ cache

def rows := Early.code prologue ++ lock.rows ++ Early.code take

theorem size : rows.length = 38 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Take
