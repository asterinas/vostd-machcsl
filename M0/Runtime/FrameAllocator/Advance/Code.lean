import M0.Runtime.FrameAllocator.Sweep.Code
import M0.Runtime.FrameAllocator.Resume.Code
import M0.Runtime.FrameAllocator.Return.Code

/-! Every site needed between two calls, including the final
return. Shared rows occur once even when the loop revisits them. -/
namespace M0.Runtime.FrameAllocator.Advance
open MachCSL M0.Early

def entry := Feed.returnPC
def body := Resume.added ++ Sweep.sites
def sites := body ++ Return.sites
def rows := Early.code sites
def extraRows := Resume.extraRows ++ Return.rows

theorem size : extraRows.length = 28 ∧ rows.length = 174 ∧
    (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Advance
