import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.ListId.Code

/-! Insert the first element of a vacant list. Both paths write
the list ID into the descriptor. The lazy path first allocates
an ID and stores it in the list itself. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL M0.Bare M0.Early

def entry := rv_next% Insert.entry [103]
def testPC := rv_next% entry [1]
def tagPC (assigned : Bool) := if assigned then (rv_next% entry [8]) else (rv_next% entry [26])
def goPC (assigned : Bool) := if assigned then (rv_next% entry [9]) else (rv_next% entry [27])
def bodyPC := rv_next% entry [11]
def tailPC := rv_next% entry [34]
def linksPC := rv_next% entry [35]
def countPC := rv_next% entry [37]
def popPC := rv_next% entry [43]
def exitPC := Insert.returnPC

def orderRow := rv_row% KA.allocatorSnapshot [entry]
def test := rv_sites% KA.allocatorSnapshot [testPC,tagPC true]
def install := rv_sites% KA.allocatorSnapshot [ListId.exitPC .insert,tagPC false]
def tagRow : Bool → Row
  | true => rv_row% KA.allocatorSnapshot [tagPC true]
  | false => rv_row% KA.allocatorSnapshot [tagPC false]
def go : Bool → List Site
  | true => rv_sites% KA.allocatorSnapshot [goPC true,bodyPC]
  | false => rv_sites% KA.allocatorSnapshot [goPC false,rv_next% entry [29]]
def empty := rv_sites% KA.allocatorSnapshot [bodyPC,rv_next% entry [16]]
def tail := rv_sites% KA.allocatorSnapshot [tailPC,linksPC]
def nextRow := rv_row% KA.allocatorSnapshot [linksPC]
def prevRow := rv_row% KA.allocatorSnapshot [rv_next% linksPC [1]]
def count := rv_sites% KA.allocatorSnapshot [countPC,popPC]
def pop := rv_sites% KA.allocatorSnapshot [popPC,rv_next% popPC [15]]
def headRows := [(entry,orderRow)] ++ code test
def tagRows (assigned : Bool) := [(tagPC assigned,tagRow assigned)] ++ code (go assigned)
def newRows := ListId.rows .insert ++ code install
def linkRows := [(linksPC,nextRow),((rv_next% linksPC [1]),prevRow)]
def endRows := code (empty ++ tail) ++ linkRows ++ code (count ++ pop)
def rows := headRows ++ (tagRows true ++ (newRows ++ tagRows false)) ++ endRows

theorem unique : (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.PushFront
