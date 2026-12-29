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
def Log.exitPC := KA.writeLog
def entry := Log.entry + 114
def dispatch := entry + 4
def exitPC : PAddr := 0xffffffff80253bfc
def returnPC := entry + 32

def window : Binary.Snapshot :=
  [⟨Log.entry.toNat,114,0x782080e7ffff50970308ff2a03d00513fb2ef72a4569f32a05e58593048505130001659700016517ef2a03a8eb2ae702e32e45853d6585131cc102231ca120230e400513ebaae7b61a94d025051300016597ffffd51704a0ff6346195485050300022517fec2faaefe4ee9fae5d6e1d2e43e⟩,
   ⟨entry.toNat,34,0x480597028e75167d00d83633761840b806b361086510e50505130000f517787675d6⟩]

def Log.save := rv_sites% window [Log.entry,Log.level]
def Log.test := rv_sites% window [Log.level,Log.make]
def Log.head := rv_sites% window [Log.make,Log.body]
def Log.data := rv_sites% window [Log.body,Feed.entry]
def Log.sites := Log.save ++ Log.test ++ Log.head ++ Log.data
def reload := rv_sites% window [entry,dispatch]
def call := rv_sites% window [dispatch,returnPC]
def sites := reload ++ call
def rows := code Log.sites ++ code sites

theorem size : rows.length = 52 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Feed
