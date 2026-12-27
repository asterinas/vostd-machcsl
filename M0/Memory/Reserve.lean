import M0.Boot.Stage

/-! Extend a reset cutpoint with a file-backed data range. Prove the
range lies in a segment with the requested permissions and is disjoint
from all resources already consumed, including all fetch windows. -/
namespace M0.Reset
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000


variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem stage.reserve {img : Image} {data : Fdt.Header} {σ : MState}
    {ram : FreeRAM} {rows : Switch.Code} {pc : Addr} {P F : IProp GF}
    (prev : stage img data σ ram rows pc P F)
    (hfit : img.fits = true) (a : PAddr) (n : Nat) (write : Bool)
    (hs : img.dataLayout a n write = true) (hram : inRam a n)
    (hf : ram.allows a n = true) :
    stage img data σ (ram.takeRange a n) rows pc P
      iprop(block a n (fun i => img.boot.byte (a.toNat + i)) ∗ F) := by
  have h := img.reserve_block (GF := GF) (post_loaded img hfit data) ram a n hs hram hf
  unfold stage resumeAt stageState at prev ⊢
  iintro ⟨Hm,Hr,Ht,HΦ⟩
  iapply prev
  iframe Hm Hr Ht
  iintro Hc Hclk Hp HT ⟨HP,Hw,⟨Hd,Hpool⟩,HF⟩
  icases h $$ Hpool with ⟨Ha,Hpool⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iframe HP Hw Hd Hpool Ha HF

end M0.Reset
