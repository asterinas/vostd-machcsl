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
def table := preparePC + 2 + 0x28000 - 0x6e
def window : Binary.Snapshot :=
  [⟨entry.toNat,46,0x1f63846ef4885579f8880124b8230004b4230004b023f9250513000285174c01faf51805b6af24c510631405b52f⟩]

def loop : Claim.Loop where
  pc := entry
  lr := rv_row% window [entry]
  check := rv_row% window [entry+4]
  sc := rv_row% window [entry+8]
  back := rv_row% window [entry+12]
  src := 11
  old := 10
  expected := 12
  result := 13
  off := 0x240

def prepare := rv_sites% window [preparePC,firstPC]
def first := rv_row% window [firstPC]
def second := rv_row% window [firstPC+4]
def order := rv_row% window [firstPC+8]
def vtable := rv_row% window [firstPC+12]
def flag := rv_sites% window [flagPC,flagPC+2]
def publish := rv_row% window [flagPC+2]
def selectList := rv_sites% window [flagPC+4,exitPC]

def fields := [(firstPC,first),(firstPC+4,second),(firstPC+8,order),(firstPC+12,vtable)]
def rows := loop.rows ++ code prepare ++ fields ++ code flag ++ [(flagPC+2,publish)] ++ code selectList
theorem size : rows.length = 14 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.FrameAllocator.Enlist
