import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Resolve.Code

/-! First insertion into a buddy set. Before claiming the descriptor
the caller verifies the size mask and resolves the physical address. -/
namespace M0.Runtime.FrameAllocator.Insert
open MachCSL M0.Early

def entry := KA.insertChunk
def returnPC := rv_next% Add.entry [86]
def initPC := rv_next% entry [14]
def shiftPC := rv_next% entry [16]
def testPC := rv_next% entry [17]
def resumePC := rv_next% entry [25]
def exitPC := rv_next% entry [30]

def push := rv_sites% KA.allocatorSnapshot [entry,initPC]
def setup := rv_sites% KA.allocatorSnapshot [initPC,shiftPC]
def shiftRow := rv_row% KA.allocatorSnapshot [shiftPC]
def check := rv_sites% KA.allocatorSnapshot [testPC,resumePC]
def resume := rv_sites% KA.allocatorSnapshot [resumePC,exitPC]
def before := code (push ++ setup) ++ [(shiftPC,shiftRow)]
def after := check ++ Resolve.sites false false ++ resume
def rows := before ++ code after

theorem size : rows.length = 45 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Insert
