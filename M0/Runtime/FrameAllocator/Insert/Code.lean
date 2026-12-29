import M0.Runtime.FrameAllocator.Resolve.Code

/-! First insertion into a buddy set. Before claiming the descriptor
the caller verifies the size mask and resolves the physical address. -/
namespace M0.Runtime.FrameAllocator.Insert
open MachCSL M0.Early

def entry := Add.entry - 0x942
def returnPC := Add.entry + 0x102
def initPC := entry + 28
def shiftPC := entry + 32
def testPC := entry + 36
def resumePC := entry + 60
def exitPC := entry + 76

def window : Binary.Snapshot :=
  [⟨entry.toNat,78,0xb52f567d0284859364e224051563010145037ca080e7000180970808893222051663e82a8d6dfff9851300c519b365058daaeceef0eaf4e6f8e2fcdee15ae556e952ed4ef14af526f922fd067131⟩]

def push := rv_sites% window [entry,initPC]
def setup := rv_sites% window [initPC,shiftPC]
def shiftRow := rv_row% window [shiftPC]
def check := rv_sites% window [testPC,resumePC]
def resume := rv_sites% window [resumePC,exitPC]
def before := code (push ++ setup) ++ [(shiftPC,shiftRow)]
def after := check ++ Resolve.sites false false ++ resume
def rows := before ++ code after

theorem size : rows.length = 45 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Insert
