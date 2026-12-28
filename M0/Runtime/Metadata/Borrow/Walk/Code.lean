import M0.Runtime.Metadata.Borrow.Root.Code

/-! Entry of the recursive boot page table walker for nonterminal
levels, stopping immediately before the first PTE load. -/
namespace M0.Runtime.Metadata.Borrow.Walk
open MachCSL M0.Early
open Root (dfsPC)

def loadPC := dfsPC+0x48

def snapshot : Binary.Snapshot :=
  [⟨dfsPC.toNat,68,0x09a1a0210ff6749300855b13fff005374a8540d50a3300b509b382c515bee00006b7fff4061355fd06b46b634589842eec5ef05af456f852fc4ee0cae4a6e8a2ec86711d⟩]

def sites : List Site := rv_sites% snapshot [dfsPC,dfsPC+0x42]
def rows := Early.code sites

theorem size : rows.length = 25 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Walk
