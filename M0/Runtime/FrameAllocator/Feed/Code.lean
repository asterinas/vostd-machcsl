import M0.Code.Advance
import M0.Layout.DecodedAddress
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Take.Code

/-! Save the iterator, log the usable range, then dispatch through
the installed physical allocator's trait object. Keep the two calls
separate so the logger has to return before the range can be added. -/
namespace M0.Runtime.FrameAllocator.Feed
open MachCSL M0.Early

def Log.entry := rv_next% Take.callee [215]
def Log.level := rv_next% Log.entry [7]
def Log.make := rv_next% Log.entry [11]
def Log.body := rv_next% Log.entry [20]
def Log.argOffset := link_addr% (BitVec.signExtend 64 (rv_addi% KA.allocatorSnapshot [rv_next% Log.body [5]]))
def Log.exitPC := KA.writeLog
def Log.formatPtr := rv_addr% KA.allocatorSnapshot [rv_next% Log.make [1],Log.body]
def Log.moduleAddr := rv_addr% KA.allocatorSnapshot [rv_next% Log.body [7],rv_next% Log.body [9]]
def Log.fileAddr := rv_addr% KA.allocatorSnapshot [rv_next% Log.body [8],rv_next% Log.body [10]]
def entry := rv_next% Log.entry [40]
def dispatch := rv_next% entry [2]
def exitPC : PAddr := KA.addFreeMemory
def returnPC := rv_next% entry [12]

def Log.save := rv_sites% KA.allocatorSnapshot [Log.entry,Log.level]
def Log.test := rv_sites% KA.allocatorSnapshot [Log.level,Log.make]
def Log.head := rv_sites% KA.allocatorSnapshot [Log.make,Log.body]
def Log.data := rv_sites% KA.allocatorSnapshot [Log.body,Feed.entry]
def Log.sites := Log.save ++ Log.test ++ Log.head ++ Log.data
def reload := rv_sites% KA.allocatorSnapshot [entry,dispatch]
def call := rv_sites% KA.allocatorSnapshot [dispatch,returnPC]
def sites := reload ++ call
def rows := code Log.sites ++ code sites

theorem size : rows.length = 52 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Feed
