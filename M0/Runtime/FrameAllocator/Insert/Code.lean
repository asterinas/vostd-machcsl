import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Resolve.Code

/-! First insertion into a buddy set. Before claiming the descriptor
the caller verifies the size mask and resolves the physical address. -/
namespace M0.Runtime.FrameAllocator.Insert
open MachCSL M0.Early

def entry := KA.insertChunk
def returnPC := Add.entry + 0x102
def initPC := entry + 28
def shiftPC := entry + 32
def testPC := entry + 36
def resumePC := entry + 60
def exitPC := entry + 76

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
