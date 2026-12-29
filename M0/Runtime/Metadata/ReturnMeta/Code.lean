import M0.Runtime.Metadata.Scan.Code

/-! The success return of frame::meta::init. The result is the
physical segment covering the descriptor array. -/
namespace M0.Runtime.Metadata.ReturnMeta
open MachCSL M0.Early

def entry : PAddr := 0xffffffff8026b8f8
def popPC := entry + 10
def exitPC := KA.ostdInit + 0xf6

def window : Binary.Snapshot :=
  [⟨entry.toNat,42,0x4603808261357dee6d126cb26c526bf27b127ab27a5279f2691664b6645660f675a67506ed5505814503⟩]

def sites := rv_sites% window [entry,entry+40]
def rows := Early.code sites

theorem size : rows.length = 19 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.ReturnMeta
