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

def window : Binary.Snapshot :=
  [⟨entry.toNat,78,0x754287ae843ef6fef2e2eecafa16fd82e182e502eab2e6aae2fafe0248014b014b814a014981863600d663638ed916fd00d736b322d772638c32962a7702ff0cb60322a6f163892a76a2fe8cb503⟩,
   ⟨laterPC.toNat,36,0x3083bbf9ded670e38ed916fd00d736b3893a8c36ded762e38c32962a7702ff0cb6038936⟩]

def read := rv_sites% window [entry,entry+12]
def direct := rv_sites% window [entry+12,entry+26]
def later := rv_sites% window [laterPC,emptyPC]
def empty := rv_sites% window [emptyPC,emptyPC+4]
def active := rv_sites% window [entry+26,trimPC]
def inactive := rv_sites% window [emptyPC+4,emptyPC+16]
def trim := rv_sites% window [trimPC,savePC]
def keep := rv_sites% window [emptyPC+16,emptyPC+18]
def save := rv_sites% window [savePC,exitPC]

def gather := read ++ (direct ++ later)
def test := active ++ inactive
def adjust := trim ++ keep
def sites := ((gather ++ empty) ++ (test ++ adjust)) ++ save
def rows := Early.code sites

theorem size : rows.length = 45 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Low
