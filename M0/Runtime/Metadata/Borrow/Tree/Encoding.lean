import M0.Runtime.Metadata.Borrow.Tree.Query
import M0.Runtime.Metadata.Borrow.Leaf.Spec

/-! The metadata leaf is a global supervisor read/write mapping.
Its PPN is the requested descriptor frame and its initial A and D
bits depend on the kernel's saved ISA extension word. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation Captured LeanRV64D.Functions

def contents (b : BootConfig) (word : PAddr) (j : Nat) :=
  Borrow.Leaf.encoded (pagePA b (BitVec.ofNat 64 j)) word

def ppn (a : PAddr) : BitVec 44 := (a >>> 12).setWidth 44

def flags (word : PAddr) : BitVec 8 :=
  (PageEntry.bits (PageEntry.enabled (Borrow.Leaf.byte word))).setWidth 8

def ad (word : PAddr) : BitVec 1 :=
  if PageEntry.enabled (Borrow.Leaf.byte word) then 1 else 0

variable {a i : PAddr} {b : BootConfig}

private theorem pageBits (page : Page b a) :
    (Encode.pageBits a).toNat = a.toNat / 4 := by
  have result := Captured.encoded page
  rw [Encode.encoded,show Encode.flagBits 0 = 0#64 by decide,BitVec.zero_or,
    BitVec.toNat_add] at result
  have bound := (Encode.pageBits a).isLt
  change ((Encode.pageBits a).toNat + 1) % 2^64 = _ at result
  omega

theorem withFlags (page : Page b a) (bits : BitVec 8) :
    Encode.pageBits a ||| bits.setWidth 64 = mkPte (ppn a) bits := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or,pageBits page,BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show bits.toNat < 2^64 by have bound := bits.isLt; omega),
    mkPte,BitVec.toNat_append,BitVec.toNat_append,BitVec.toNat_append]
  apply congrArg (fun n => n ||| bits.toNat)
  have bound := page.top
  have aligned := page.aligned
  rw [ppn,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change _ = ((0 ||| a.toNat / 2^12 % 2^44) <<< 2 ||| 0) <<< 8
  rw [Nat.zero_or,Nat.or_zero,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  omega

theorem encoded (page : Page b a) (word : PAddr) :
    Borrow.Leaf.encoded a word = mkPte (ppn a) (flags word) := by
  rw [← withFlags page,Borrow.Leaf.encoded,PageEntry.value,flags]
  cases PageEntry.enabled (Borrow.Leaf.byte word) <;> rfl

theorem permissions (word : PAddr) :
    pte_is_non_leaf (Mk_PTE_Flags (flags word)) = false ∧
    _get_PTE_Flags_V (flags word) = 1 ∧
    _get_PTE_Flags_R (flags word) = 1 ∧
    _get_PTE_Flags_W (flags word) = 1 ∧
    _get_PTE_Flags_X (flags word) = 0 ∧
    _get_PTE_Flags_U (flags word) = 0 ∧
    _get_PTE_Flags_G (flags word) = 1 ∧
    _get_PTE_Flags_A (flags word) = ad word ∧
    _get_PTE_Flags_D (flags word) = ad word := by
  unfold flags ad
  cases PageEntry.enabled (Borrow.Leaf.byte word) <;> decide

theorem Uniform.descriptor {word : PAddr} {n : Nat} {m : Model}
    (h : Uniform b n m (contents b word))
    (p : Plan b) (covered : Descriptor.covered b) (prior : i.toNat < n) :
    lookup m (target b i) = mkPte (ppn (pagePA b i)) (flags word) := by
  rw [h.mapped p covered prior,contents,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact encoded (descriptorPage p covered
    ((loopBound p.valid).mpr (Nat.lt_of_lt_of_le prior h.bound))) word

end M0.Runtime.Metadata.Borrow.Tree
