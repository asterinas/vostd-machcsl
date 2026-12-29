import M0.Runtime.Metadata.Borrow.Publish.Code

/-! Dereference the closure's captured descriptor count, save it for the
mapping loop, and skip that loop if the count is zero. -/
namespace M0.Runtime.Metadata.Borrow.Capture
open MachCSL M0.Early

def setupPC := Publish.exitPC - 0xa8
def emptyPC := Publish.exitPC + 8

def snapshot : Binary.Snapshot :=
  [⟨Publish.exitPC.toNat,10,0x4401f929f82a61086008⟩]

def sites : List Site := rv_sites% snapshot [Publish.exitPC,emptyPC]
def rows := Early.code sites

theorem size : rows.length = 4 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Capture
