import M0.Runtime.Metadata.Borrow.Skip.Code

/-! The common return path from a walker frame. -/
namespace M0.Runtime.Metadata.Borrow.Finish
open MachCSL M0.Early
open Skip (exitPC)

def snapshot : Binary.Snapshot :=
  [⟨exitPC.toNat,24,0x25f3808261256be27b027aa27a4279e2690664a6644660e6⟩]

def sites : List Site := rv_sites% snapshot [exitPC,exitPC+22]
def rows := Early.code sites

theorem size : rows.length = 11 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Finish
