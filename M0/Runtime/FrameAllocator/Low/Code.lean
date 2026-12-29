import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Find.Code

/-! Split one usable region around the consumed low-memory range.
The out-of-line path handles a region whose base is at or below
the low cursor, and the case of an empty exclusion. -/
namespace M0.Runtime.FrameAllocator.Low
open MachCSL M0.Early

def entry := Find.hit
def laterPC := entry + 0x22a
def emptyPC := laterPC + 16
def maskPC (used : Bool) := if used then entry + 26 else emptyPC + 4
def trimPC := entry + 38
def savePC := entry + 40
def exitPC := entry + 76

def read := rv_sites% KA.allocatorSnapshot [entry,entry+12]
def direct := rv_sites% KA.allocatorSnapshot [entry+12,entry+26]
def later := rv_sites% KA.allocatorSnapshot [laterPC,emptyPC]
def empty := rv_sites% KA.allocatorSnapshot [emptyPC,emptyPC+4]
def active := rv_sites% KA.allocatorSnapshot [entry+26,trimPC]
def inactive := rv_sites% KA.allocatorSnapshot [emptyPC+4,emptyPC+16]
def trim := rv_sites% KA.allocatorSnapshot [trimPC,savePC]
def keep := rv_sites% KA.allocatorSnapshot [emptyPC+16,emptyPC+18]
def save := rv_sites% KA.allocatorSnapshot [savePC,exitPC]

def gather := read ++ (direct ++ later)
def test := active ++ inactive
def adjust := trim ++ keep
def sites := ((gather ++ empty) ++ (test ++ adjust)) ++ save
def rows := Early.code sites

theorem size : rows.length = 45 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Low
