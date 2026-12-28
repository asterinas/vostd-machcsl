import M0.Runtime.Metadata.Borrow.Walk.Code

/-! One non-recursive iteration, in execution order. -/
namespace M0.Runtime.Metadata.Borrow.Skip
open MachCSL M0.Early
open Root (dfsPC)
open Walk (loadPC)

def advancePC := dfsPC + 0x42
def exitPC := dfsPC + 0x8e

def snapshot : Binary.Snapshot :=
  [⟨advancePC.toNat,18,0xff5599e300f575930009b5030549856309a1⟩]

def sites : List Site :=
  (rv_sites% snapshot [loadPC,dfsPC+0x54]) ++ (rv_sites% snapshot [advancePC,loadPC])

def rows := Early.code sites

end M0.Runtime.Metadata.Borrow.Skip
