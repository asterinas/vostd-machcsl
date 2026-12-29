import M0.Layout.DecodedAddress
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Take.Code

/-! Save the iterator, log the usable range, then dispatch through
the installed physical allocator's trait object. Keep the two calls
separate so the logger has to return before the range can be added. -/
namespace M0.Runtime.FrameAllocator.Feed
open MachCSL M0.Early

def Log.entry := Take.callee + 0x252
def Log.level := Log.entry + 14
def Log.make := Log.entry + 28
def Log.body := Log.entry + 58
def Log.argOffset := link_addr% (BitVec.signExtend 64 (rv_addi% KA.allocatorSnapshot [Log.body+12]))
def Log.exitPC := KA.writeLog
def Log.formatPtr := rv_addr% KA.allocatorSnapshot [Log.make+4,Log.body]
def Log.moduleAddr := rv_addr% KA.allocatorSnapshot [Log.body+16,Log.body+24]
def Log.fileAddr := rv_addr% KA.allocatorSnapshot [Log.body+20,Log.body+28]
def entry := Log.entry + 114
def dispatch := entry + 4
def exitPC : PAddr := KA.addFreeMemory
def returnPC := entry + 32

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
