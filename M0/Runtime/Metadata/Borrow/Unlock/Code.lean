import M0.Runtime.Metadata.Borrow.Leaf.Code
import M0.Runtime.Metadata.Borrow.Guard.Code

/-! After the last descriptor, the borrower releases the spin lock,
calls dec_guard_count, then returns through its saved stack frame. -/
namespace M0.Runtime.Metadata.Borrow.Unlock
open MachCSL M0.Early

def restoredPC := Leaf.done + 20

def snapshot : Binary.Snapshot :=
  [⟨Leaf.done.toNat,54,0xa5178082612d7de66d0a6caa6c4a6bea7b0a7aaa7a4a79ea690e64ae644e60ee8522f3a080e700012097000904230310000f69224401⟩]

def sites : List Site := rv_sites% snapshot [Leaf.done,restoredPC]
def rows := Early.code sites

theorem size : rows.length = 6 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Unlock
