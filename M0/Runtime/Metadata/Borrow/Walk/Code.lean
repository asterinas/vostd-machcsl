import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Root.Code

/-! Entry of the recursive boot page table walker for nonterminal
levels, stopping immediately before the first PTE load. -/
namespace M0.Runtime.Metadata.Borrow.Walk
open MachCSL M0.Early
open Root (dfsPC)

def loadPC := dfsPC+0x48

def sites : List Site := rv_sites% KA.metadataSnapshot [dfsPC,dfsPC+0x42]
def rows := Early.code sites

theorem size : rows.length = 25 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Walk
