import M0.Code.MetadataImage
import M0.Runtime.Metadata.Track.Code
import M0.Runtime.AtomicAmo

/-! Read both consumed portions of the allocator under its lock. The
uncontended branch jumps past the spin loop before inspecting the tag. -/
namespace M0.Runtime.Metadata.Snapshot
open MachCSL M0.Early M0.Bare

def entry := Track.exitPC
def loaded := entry + 24
def releasePC := loaded + 26
def exitPC := releasePC + 8

def amo := rv_row% KA.metadataSnapshot [entry]
def lock := Atomic.allocatorUpdate entry amo 12 10 11
def test := rv_sites% KA.metadataSnapshot [entry+4,entry+12]
def read := rv_sites% KA.metadataSnapshot [loaded,exitPC]
def sites := test ++ read
def rows := lock.rows ++ Early.code sites

theorem size : rows.length = 18 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Snapshot
