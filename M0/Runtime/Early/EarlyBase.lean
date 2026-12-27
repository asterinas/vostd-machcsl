import M0.Boot.Paging.Mapped

/-! Physical byte ranges for early boot, indexed relative to the base
address. The same ownership can describe an arbitrary stack, ELF
read-only data, or the portion of the firmware DTB after its header. -/

namespace M0.Early

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare

abbrev Bytes := Nat → BitVec 8

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def block (base : Addr) (n : Nat) (vs : Bytes) : IProp GF := iprop%
  [∗list] j ∈ List.range n, ctxByte curCtx (base + BitVec.ofNat 64 j) (DFrac.own 1) (vs j)

theorem block_split (base : Addr) (n m : Nat) (vs : Bytes) :
    block (GF := GF) base (n + m) vs ⊣⊢
      iprop(block base n vs ∗ block (base + BitVec.ofNat 64 n) m (fun j => vs (n + j))) := by
  unfold block
  rw [List.range_add]
  refine BigSepL.bigSepL_append.trans ?_
  rw [BigSepL.bigSepL_map]
  simp only [BitVec.ofNat_add, BitVec.add_assoc]
  exact .rfl

theorem block_congr {base : Addr} {n : Nat} {xs ys : Bytes}
    (h : ∀ i, i < n → xs i = ys i) : block (GF := GF) base n xs ⊢ block base n ys := by
  unfold block
  apply BigSepL.bigSepL_mono
  intro k i hi
  rw [h i (List.mem_range.mp (List.mem_of_getElem? hi))]

end M0.Early
