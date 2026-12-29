import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Find.Code

/-! Split one usable region around the consumed low-memory range.
The out-of-line path handles a region whose base is at or below
the low cursor, and the case of an empty exclusion. -/
namespace M0.Runtime.FrameAllocator.Low
open MachCSL M0.Early

def entry := Find.hit
def laterPC := rv_next% entry [208]
def emptyPC := rv_next% laterPC [6]
def maskPC (used : Bool) := if used then (rv_next% entry [9]) else (rv_next% emptyPC [2])
def trimPC := rv_next% entry [13]
def savePC := rv_next% entry [14]
def exitPC := rv_next% entry [32]

def read := rv_sites% KA.allocatorSnapshot [entry,rv_next% entry [4]]
def direct := rv_sites% KA.allocatorSnapshot [rv_next% entry [4],rv_next% entry [9]]
def later := rv_sites% KA.allocatorSnapshot [laterPC,emptyPC]
def empty := rv_sites% KA.allocatorSnapshot [emptyPC,rv_next% emptyPC [2]]
def active := rv_sites% KA.allocatorSnapshot [rv_next% entry [9],trimPC]
def inactive := rv_sites% KA.allocatorSnapshot [rv_next% emptyPC [2],rv_next% emptyPC [6]]
def trim := rv_sites% KA.allocatorSnapshot [trimPC,savePC]
def keep := rv_sites% KA.allocatorSnapshot [rv_next% emptyPC [6],rv_next% emptyPC [7]]
def save := rv_sites% KA.allocatorSnapshot [savePC,exitPC]

def gather := read ++ (direct ++ later)
def test := active ++ inactive
def adjust := trim ++ keep
def sites := ((gather ++ empty) ++ (test ++ adjust)) ++ save
def rows := Early.code sites

theorem size : rows.length = 45 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Low
