import M0.Runtime.FrameAllocator.Add.Code
import M0.Code.Project

/-! The disabled-interrupt exit of add_free_memory. The two CSR
restore blocks are skipped only after checking the saved bits. -/
namespace M0.Runtime.FrameAllocator.ReturnAdd
open MachCSL M0.Early

def entry := Add.entry + 0x1ba
def releasePC := entry + 12
def testPC := entry + 30
def popPC := entry + 40
def exitPC := Feed.returnPC

def window : Binary.Snapshot :=
  [⟨entry.toNat,26,0x4509c5816942000604230310000fe2080019f593410635036622⟩,
   ⟨testPC.toNat,6,0x450900090563⟩,
   ⟨popPC.toNat,32,0x7517808261096de27d027ca27c427be26b066aa66a4669e6790674a6744670e6⟩]

def publish := rv_sites% window [entry,releasePC]
def release := rv_sites% window [releasePC,releasePC+8]
def checks := rv_sites% window [releasePC+8,entry+24] ++ rv_sites% window [testPC,testPC+4]
def pop := rv_sites% window [popPC,popPC+30]
def sites := (publish ++ release ++ checks) ++ pop
def rows := Early.code sites

theorem size : rows.length = 24 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.ReturnAdd
