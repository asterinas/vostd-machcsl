import M0.Runtime.Metadata.Borrow.Acquire.Code

/-! The lazy constructor reads SATP and calls the depth-first walker. -/
namespace M0.Runtime.Metadata.Borrow.Root
open MachCSL M0.Early M0.Bare
open Acquire (initPC)

def dfsPC := initPC + 14 + 0x78a
def returnPC := initPC + 22

def snapshot : Binary.Snapshot :=
  [⟨initPC.toNat,22,0x78a080e7000000978526459100855493055218002573⟩]

def csr : Row := rv_row% snapshot [initPC]
def body : List Site := rv_sites% snapshot [initPC+4,returnPC]
def rows := (initPC,csr) :: Early.code body

theorem size : rows.length = 7 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Root
