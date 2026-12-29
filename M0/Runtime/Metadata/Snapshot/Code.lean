import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Track.Code
import M0.Runtime.AtomicAmo

/-! Read both consumed portions of the allocator under its lock. The
uncontended branch jumps past the spin loop before inspecting the tag. -/
namespace M0.Runtime.Metadata.Snapshot
open MachCSL M0.Early M0.Bare

def entry := Track.exitPC
def loaded := rv_next% entry [8]
def releasePC := rv_next% loaded [12]
def exitPC := rv_next% releasePC [2]

def amo := rv_row% KA.metadataSnapshot [entry]
def lock := Atomic.allocatorUpdate entry amo 12 10 11
def test := rv_sites% KA.metadataSnapshot [rv_next% entry [1],rv_next% entry [4]]
def read := rv_sites% KA.metadataSnapshot [loaded,exitPC]
def sites := test ++ read
def rows := lock.rows ++ Early.code sites

theorem size : rows.length = 18 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Snapshot
