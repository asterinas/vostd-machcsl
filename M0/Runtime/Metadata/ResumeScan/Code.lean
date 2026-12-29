import M0.Runtime.Metadata.Scan.Code

/-! After a constructor call the success path jumps back to the
iterator. The right-hand candidate can bypass the initial spill
and share the last three save instructions and call site. -/
namespace M0.Runtime.Metadata.ResumeScan
open MachCSL M0.Early

def pendingPC := Scan.headerPC+24
def reloadPC := Scan.savePC+16

def window : Binary.Snapshot :=
  [⟨Scan.returnPC.toNat,18,0xe5eeb56d86ea856645852e0514630e014503⟩,
   ⟨pendingPC.toNat,26,0xf56302bb8763458910c5e9630b856610620c00b98633004b9593⟩]

def unpack := rv_sites% window [Scan.returnPC,Scan.returnPC+16]
def fetch := rv_sites% window [pendingPC,pendingPC+18]
def miss := rv_sites% window [pendingPC+18,pendingPC+24]
def added := unpack ++ fetch ++ miss
def extra := Early.code added
def sites := Scan.sites ++ added
def rows := Early.code sites

theorem size : extra.length = 14 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.ResumeScan
