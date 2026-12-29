import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Start.Code

/-! Test for table exhaustion before loading the tag byte. The
iterator advances by 24 bytes on every nonterminal step. -/
namespace M0.Runtime.FrameAllocator.Find
open MachCSL M0.Early

def entry := Start.loopPC
def stop := rv_next% entry [226]
def hit := rv_next% entry [5]

def check := rv_sites% KA.allocatorSnapshot [entry,rv_next% entry [1]]
def read := rv_sites% KA.allocatorSnapshot [rv_next% entry [1],hit]
def sites := check ++ read
def rows := Early.code sites

theorem size : rows.length = 5 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Find
