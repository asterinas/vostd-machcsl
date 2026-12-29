import M0.Runtime.FrameAllocator.ListId.Code

/-! Insert the first element of a vacant list. Both paths write
the list ID into the descriptor. The lazy path first allocates
an ID and stores it in the list itself. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL M0.Bare M0.Early

def entry := Insert.entry + 0x120
def testPC := entry + 2
def tagPC (assigned : Bool) := if assigned then entry+20 else entry+64
def bodyPC := entry + 26
def tailPC := entry + 80
def linksPC := entry + 82
def countPC := entry + 86
def popPC := entry + 102
def exitPC := Insert.returnPC

def window : Binary.Snapshot :=
  [⟨entry.toNat,42,0x8617a035e584c59de284e61d86aa6610e59d862afc90ca19610c6d10956e051616b57a63020005936888⟩,
   ⟨(tagPC false).toNat,70,0xc13808261296de67d067ca67c467be66b0a6aaa6a4a69ea790a74aa744a70ea40cdb023e90c964e0585400db603690ce490e08ce504f9f9e204da7986aa6590d9f9862afc90⟩]

def orderRow := rv_row% window [entry]
def test := rv_sites% window [testPC,tagPC true]
def install := rv_sites% ListId.window [ListId.exitPC .insert,tagPC false]
def tagRow : Bool → Row
  | true => rv_row% window [tagPC true]
  | false => rv_row% window [tagPC false]
def go : Bool → List Site
  | true => rv_sites% window [tagPC true+2,bodyPC]
  | false => rv_sites% window [tagPC false+2,tagPC false+6]
def empty := rv_sites% window [bodyPC,entry+36]
def tail := rv_sites% window [tailPC,linksPC]
def nextRow := rv_row% window [linksPC]
def prevRow := rv_row% window [linksPC+2]
def count := rv_sites% window [countPC,popPC]
def pop := rv_sites% window [popPC,popPC+30]
def headRows := [(entry,orderRow)] ++ code test
def tagRows (assigned : Bool) := [(tagPC assigned,tagRow assigned)] ++ code (go assigned)
def newRows := ListId.rows .insert ++ code install
def linkRows := [(linksPC,nextRow),(linksPC+2,prevRow)]
def endRows := code (empty ++ tail) ++ linkRows ++ code (count ++ pop)
def rows := headRows ++ (tagRows true ++ (newRows ++ tagRows false)) ++ endRows

theorem unique : (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.PushFront
