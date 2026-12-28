import M0.Runtime.Metadata.Borrow.Dive.Code

/-! After the recursive walk, pack the child PA and flags on the
parent frame and call the RISC-V implementation of PteTrait.from_repr. -/
namespace M0.Runtime.Metadata.Borrow.Update
open MachCSL M0.Early

def fromReprPC := Dive.returnPC + 18 + 0xb000 + (-0x6b8)
def returnPC := Dive.returnPC + 26

def snapshot : Binary.Snapshot :=
  [⟨Dive.returnPC.toNat,26,0x948080e70000b09785a20028e84a00a104a301510423040b8513⟩]

def sites : List Site := rv_sites% snapshot [Dive.returnPC,returnPC]
def rows := Early.code sites

theorem size : rows.length = 8 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Update
