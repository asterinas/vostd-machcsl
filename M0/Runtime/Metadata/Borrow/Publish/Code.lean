import M0.Runtime.Metadata.Borrow.Root.Code

/-! The first borrow marks the table initialized, then installs the root.
Both stores precede the first read from the borrower's captured arguments. -/
namespace M0.Runtime.Metadata.Borrow.Publish
open MachCSL M0.Early

def exitPC := Root.returnPC + 10

def snapshot : Binary.Snapshot :=
  [⟨Root.returnPC.toNat,10,0x00993c2300a938234505⟩]

def sites : List Site := rv_sites% snapshot [Root.returnPC,exitPC]
def rows := Early.code sites

theorem size : rows.length = 3 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Publish
