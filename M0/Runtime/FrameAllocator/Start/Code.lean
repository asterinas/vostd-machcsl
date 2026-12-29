import M0.Runtime.FrameAllocator.Take.Code

/-! Initialize the forward iterator over EARLY_INFO. -/
namespace M0.Runtime.FrameAllocator.Start
open MachCSL M0.Early

def entry := Take.exitPC
def flagPC := entry + 14
def countPC := entry + 30
def initPC := entry + 40
def resumePC := entry + 82
def loopPC := entry + 84

def window : Binary.Snapshot :=
  [⟨entry.toNat,86,0x0f638566409904010f934f094ea114810e130d8103930681031300bc84b303850c9395b2059200359613030102932ac5ff63201006137d8c2ed617630230000f46890705860395aae482e082aa25051300023517658d⟩]

def zero := rv_sites% window [entry,flagPC]
def flag := rv_sites% window [flagPC,countPC]
def check := rv_sites% window [countPC,initPC]
def init := rv_sites% window [initPC,resumePC]
def resume := rv_sites% window [resumePC,loopPC]
def sites := zero ++ flag ++ check ++ init ++ resume
def rows := Early.code sites

theorem size : rows.length = 27 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Start
