import M0.Runtime.FrameAllocator.Submit.Code

/-! After a fully consumed row, the MOV before the BEQ copies
the saved next-row cursor back into a0. -/
namespace M0.Runtime.FrameAllocator.Sweep
open MachCSL M0.Early

def entry := Start.loopPC
def sites := Start.resume ++ Submit.sites
def rows := Early.code sites

theorem size : rows.length = 146 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Sweep
