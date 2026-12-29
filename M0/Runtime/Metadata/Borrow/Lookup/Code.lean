import M0.Runtime.Metadata.Borrow.Index.Code

namespace M0.Runtime.Metadata.Borrow.Lookup
open MachCSL M0.Early

def missPC := Index.loadPC + 18
def hitPC := Index.loadPC + 0x206

def snapshot : Binary.Snapshot :=
  [⟨Index.loadPC.toNat,20,0xb5031e059c63001575930005bc0365a6000d3503⟩]

def sites : List Site := rv_sites% snapshot [Index.loadPC,missPC]
def rows := Early.code sites

theorem size : rows.length = 5 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Lookup
