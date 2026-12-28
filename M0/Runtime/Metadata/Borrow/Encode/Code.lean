import M0.Runtime.Metadata.Borrow.Update.Code

/-! The pointer variant (tag = 1) of PteTrait.from_repr. The
trailing halfword closes the fetch window for the compressed JR. -/
namespace M0.Runtime.Metadata.Borrow.Encode
open MachCSL M0.Early

def snapshot : Binary.Snapshot :=
  [⟨Update.fromReprPC.toNat,68,0xb5978082014160a2852e001505938d4d8df13005751382318189ffc00637050aee6de0328e6d3ff60613165a00154503567d650c02c59b634605c98d00054583e4061141⟩]

def sites : List Site := rv_sites% snapshot [Update.fromReprPC,Update.fromReprPC+66]
def rows := Early.code sites

theorem size : rows.length = 26 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Encode
