import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Start.Code

/-! Test for table exhaustion before loading the tag byte. The
iterator advances by 24 bytes on every nonterminal step. -/
namespace M0.Runtime.FrameAllocator.Find
open MachCSL M0.Early

def entry := Start.loopPC
def stop := entry + 0x25e
def hit := entry + 18

def check := rv_sites% KA.allocatorSnapshot [entry,entry+4]
def read := rv_sites% KA.allocatorSnapshot [entry+4,hit]
def sites := check ++ read
def rows := Early.code sites

theorem size : rows.length = 5 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Find
