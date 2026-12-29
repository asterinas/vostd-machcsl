import M0.Layout.DecodedAddress
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Insert.Code
import M0.Runtime.Metadata.Claim.Loop

/-! Claim the first descriptor of a new free chunk. The store conditional
can retry. The exclusive reference is published only after the next,
previous, order and vtable fields have been initialized. -/
namespace M0.Runtime.FrameAllocator.Enlist
open MachCSL M0.Early Metadata

def entry := Insert.exitPC
def preparePC := entry + 14
def firstPC := entry + 24
def flagPC := entry + 38
def exitPC := entry + 44
def table := rv_addr% KA.allocatorSnapshot [preparePC+2,preparePC+6]
def loop : Claim.Loop where
  pc := entry
  lr := rv_row% KA.allocatorSnapshot [entry]
  check := rv_row% KA.allocatorSnapshot [entry+4]
  sc := rv_row% KA.allocatorSnapshot [entry+8]
  back := rv_row% KA.allocatorSnapshot [entry+12]
  src := 11
  old := 10
  expected := 12
  result := 13
  off := 0x240

def prepare := rv_sites% KA.allocatorSnapshot [preparePC,firstPC]
def first := rv_row% KA.allocatorSnapshot [firstPC]
def second := rv_row% KA.allocatorSnapshot [firstPC+4]
def order := rv_row% KA.allocatorSnapshot [firstPC+8]
def vtable := rv_row% KA.allocatorSnapshot [firstPC+12]
def flag := rv_sites% KA.allocatorSnapshot [flagPC,flagPC+2]
def publish := rv_row% KA.allocatorSnapshot [flagPC+2]
def selectList := rv_sites% KA.allocatorSnapshot [flagPC+4,exitPC]

def fields := [(firstPC,first),(firstPC+4,second),(firstPC+8,order),(firstPC+12,vtable)]
def rows := loop.rows ++ code prepare ++ fields ++ code flag ++ [(flagPC+2,publish)] ++ code selectList
theorem size : rows.length = 14 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Enlist
