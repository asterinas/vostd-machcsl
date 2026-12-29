import M0.Runtime.Metadata.Borrow.Setup.Code

namespace M0.Runtime.Metadata.Borrow.Index
open MachCSL M0.Early

def loadPC := Setup.loopPC + 30

def snapshot : Binary.Snapshot :=
  [⟨Setup.loopPC.toNat,32,0x35039d2a756201b57d3302495513992a01698933051a813100ca199361086506⟩]

def sites : List Site := rv_sites% snapshot [Setup.loopPC,loadPC]
def rows := Early.code sites

theorem size : rows.length = 11 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Index
