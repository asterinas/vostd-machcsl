import M0.Runtime.Metadata.Borrow.Code

/-! The first successful return publishes the metadata interval before
the allocator is locked again. The trap on a nonzero result is unexecuted. -/
namespace M0.Runtime.Metadata.Track
open MachCSL M0.Early M0.Bare

def exitPC := Borrow.returnPC + 44
def snapshot : Binary.Snapshot :=
  [⟨Borrow.returnPC.toNat,46,0x262f4585f4660513f82af42e952e00021617053275826562ed25b023eca4b6230002159700021497654252051363⟩]

def sites := rv_sites% snapshot [Borrow.returnPC,exitPC]
def rows := Early.code sites

theorem size : rows.length = 15 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Track
