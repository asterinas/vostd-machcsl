import M0.Runtime.Metadata.Borrow.Captured.Index
import M0.Runtime.Metadata.Borrow.Setup.Spec

/-! The three offsets below the Sv48 root. Masking a byte offset keeps
each load inside its page, independently of the metadata loop index. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL M0.Early Allocation

def slotIndex (va : PAddr) (shift : Nat) := va.toNat / 2^(shift+3) % 512

theorem slotBound (va : PAddr) (shift : Nat) : slotIndex va shift < 512 :=
  Nat.mod_lt _ (by decide)

theorem slotWord (a va : PAddr) (shift : Nat) :
    a + ((va >>> shift) &&& 4088) = wordAt a (slotIndex va shift) := by
  unfold wordAt
  rw [slotIndex,Nat.mul_comm,← pteOffset,BitVec.ofNat_toNat]
  rfl

variable {a i : PAddr} {b : BootConfig}

theorem tableAccess {spill : Bool} (p : Plan b spill) (page : Page b a) (va : PAddr) (shift : Nat) :
    physical ((a + Setup.direct) + ((va >>> shift) &&& 4088)) = a + ((va >>> shift) &&& 4088) ∧
    legal ((a + Setup.direct) + ((va >>> shift) &&& 4088)) 8 b.ram = true := by
  rw [slotWord,slotWord,BitVec.add_comm a Setup.direct]
  exact page.dstLegal p (slotBound va shift)

theorem level3 (p : Plan b) (map : Descriptor.covered b) (hi : i < Descriptor.pages b) :
    slotIndex (target b i) 27 = pageNo b i / 262144 % 512 := by
  rw [slotIndex,address p map hi]
  omega

theorem level2 (p : Plan b) (map : Descriptor.covered b) (hi : i < Descriptor.pages b) :
    slotIndex (target b i) 18 = pageNo b i / 512 % 512 := by
  rw [slotIndex,address p map hi]
  omega

theorem level1 (p : Plan b) (map : Descriptor.covered b) (hi : i < Descriptor.pages b) :
    slotIndex (target b i) 9 = pageNo b i % 512 := by
  rw [slotIndex,address p map hi]
  omega

theorem firstLevel3 (p : Plan b) (map : Descriptor.covered b) (hi : 0 < Descriptor.pages b) :
    slotIndex (target b 0) 27 = 0 := by
  rw [level3 p map hi,pageNo]
  have base := p.bottom
  rw [p.table_eq] at base
  have small : Input.Tail.apPA.toNat ≤ 0x40000 * 262144 := by decide +kernel
  change (b.ram.base / 0x40000 + 0) / 262144 % 512 = 0
  omega

end M0.Runtime.Metadata.Borrow.Captured
