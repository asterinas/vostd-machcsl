import M0.Runtime.Metadata.Borrow.Skip.Code

/-! The non-leaf branch following the shared LD, ANDI and BNE.
The eight new PCs compute the child address and call the walker. -/
namespace M0.Runtime.Metadata.Borrow.Dive
open MachCSL M0.Early
open Walk (loadPC)

def startPC := loadPC+12
def returnPC := startPC+26

def snapshot : Binary.Snapshot :=
  [⟨startPC.toNat,26,0xf9a080e70000009785a6854a08057b930165f933810900251593⟩]

def sites : List Site := rv_sites% snapshot [startPC,returnPC]
def rows := Early.code sites

theorem size : rows.length = 8 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Dive
