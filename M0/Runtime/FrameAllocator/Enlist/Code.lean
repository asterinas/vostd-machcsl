import M0.Code.Advance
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
def preparePC := rv_next% entry [4]
def firstPC := rv_next% entry [7]
def flagPC := rv_next% entry [11]
def exitPC := rv_next% entry [14]
def table := rv_addr% KA.allocatorSnapshot [rv_next% preparePC [1],rv_next% preparePC [2]]
def loop : Claim.Loop where
  pc := entry
  lr := rv_row% KA.allocatorSnapshot [entry]
  check := rv_row% KA.allocatorSnapshot [rv_next% entry [1]]
  sc := rv_row% KA.allocatorSnapshot [rv_next% entry [2]]
  back := rv_row% KA.allocatorSnapshot [rv_next% entry [3]]
  src := 11
  old := 10
  expected := 12
  result := 13
  off := 0x240

def prepare := rv_sites% KA.allocatorSnapshot [preparePC,firstPC]
def first := rv_row% KA.allocatorSnapshot [firstPC]
def second := rv_row% KA.allocatorSnapshot [rv_next% firstPC [1]]
def order := rv_row% KA.allocatorSnapshot [rv_next% firstPC [2]]
def vtable := rv_row% KA.allocatorSnapshot [rv_next% firstPC [3]]
def flag := rv_sites% KA.allocatorSnapshot [flagPC,rv_next% flagPC [1]]
def publish := rv_row% KA.allocatorSnapshot [rv_next% flagPC [1]]
def selectList := rv_sites% KA.allocatorSnapshot [rv_next% flagPC [2],exitPC]

def fields := [(firstPC,first),((rv_next% firstPC [1]),second),((rv_next% firstPC [2]),order),((rv_next% firstPC [3]),vtable)]
def rows := loop.rows ++ code prepare ++ fields ++ code flag ++ [((rv_next% flagPC [1]),publish)] ++ code selectList
theorem size : rows.length = 14 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Enlist
