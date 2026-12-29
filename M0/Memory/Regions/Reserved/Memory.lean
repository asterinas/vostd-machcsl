import M0.Memory.Regions.Reserved.Path

/-! Share the two-byte overlaps with previously visited compressed
instructions on both sides of new control-flow edges. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def reservedPCs := dramPCs ++ Reserved.extraRows.map Prod.fst

theorem reserved_count : reservedPCs.length = 2317 ∧ reservedPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset

structure ReservedInput (img : Image) (data : Fdt.Header) : Prop extends DramInput img data where
  lookup : Reserved.inputOK (roBytes img) (fun i => data (40 + i)) = true
  lookupCode : codeOK img Reserved.extraRows = true
  lookupLayout : img.codeLayout Reserved.extraRows = true

theorem ReservedInput.extension {img : Image} {data : Fdt.Header} (h : ReservedInput img data) :
    Extension img afterDram dramRows Reserved.extraRows :=
  ⟨h.toDramInput.extension.checked, h.lookupCode, h.lookupLayout,
    fetch_coverage% afterDram dramRows Reserved.extraRows⟩

def afterReserved := afterDram.takeRows Reserved.extraRows

end Reset
end M0
