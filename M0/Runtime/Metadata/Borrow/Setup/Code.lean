import M0.Runtime.Metadata.Borrow.Capture.Code

/-! Set up the loop over descriptor pages and jump to its first test. -/
namespace M0.Runtime.Metadata.Borrow.Setup
open MachCSL M0.Early
open Capture (setupPC)

def loopPC := setupPC + 0x128
def snapshot : Binary.Snapshot :=
  [⟨setupPC.toNat,96,0x4509a0f1e8eee82a40250513f02e0003659702030537f42aff8505130002351788c50a930003649700037517ff850d93fc2694dee0ae680ce4ae640cf0aefff505936505ec2a033c95134c85ecaa8121fff005371bbe02db9b135bfd4a01e44a⟩]

def sites : List Site := rv_sites% snapshot [setupPC,setupPC+0x5e]
def rows := Early.code sites

theorem size : rows.length = 34 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Setup
