import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Take.Code

/-! Initialize the forward iterator over EARLY_INFO. -/
namespace M0.Runtime.FrameAllocator.Start
open MachCSL M0.Early

def entry := Take.exitPC
def flagPC := rv_next% entry [5]
def countPC := rv_next% entry [10]
def initPC := rv_next% entry [13]
def resumePC := rv_next% entry [26]
def loopPC := rv_next% entry [27]

def zero := rv_sites% KA.allocatorSnapshot [entry,flagPC]
def flag := rv_sites% KA.allocatorSnapshot [flagPC,countPC]
def check := rv_sites% KA.allocatorSnapshot [countPC,initPC]
def init := rv_sites% KA.allocatorSnapshot [initPC,resumePC]
def resume := rv_sites% KA.allocatorSnapshot [resumePC,loopPC]
def sites := zero ++ flag ++ check ++ init ++ resume
def rows := Early.code sites

theorem size : rows.length = 27 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Start
