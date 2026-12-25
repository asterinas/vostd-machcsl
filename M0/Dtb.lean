import M0.RustFdtBase

/-! The input file for a firmware-supplied device tree. The loader
checks the physical extent and the two tests in Fdt::from_ptr. -/

namespace M0.Dtb
open MachCSL M0.Rust

def byte (dt : File) (i : Nat) : BitVec 8 := BitVec.ofNat 8 (dt.byte i)

def fits (dt : File) : Bool := decide (Fdt.Accepts (byte dt) ∧
  (Fdt.word (byte dt) 1).toNat = dt.size ∧ dtb.toNat + dt.size ≤ ramEnd)

theorem readable {dt : File} (h : fits dt = true) :
    Fdt.Accepts (byte dt) ∧ 40 ≤ dt.size ∧ dtb.toNat + dt.size ≤ ramEnd := by
  obtain ⟨ha, he, hm⟩ := of_decide_eq_true h
  exact ⟨ha, he ▸ ha.size, hm⟩

end M0.Dtb
