import M0.Code.Advance
import M0.Code.MetadataImage
import M0.Runtime.Metadata.Borrow.Root.Code

/-! Entry of the recursive boot page table walker for nonterminal
levels, stopping immediately before the first PTE load. -/
namespace M0.Runtime.Metadata.Borrow.Walk
open MachCSL M0.Early
open Root (dfsPC)

def loadPC := rv_next% dfsPC [27]

def sites : List Site := rv_sites% KA.metadataSnapshot [dfsPC,rv_next% dfsPC [25]]
def rows := Early.code sites

theorem size : rows.length = 25 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Walk
