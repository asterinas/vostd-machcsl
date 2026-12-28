import M0.DeviceTree.Parser.RustFdtBase

/-! The input file for a firmware-supplied device tree. The loader
checks the physical extent and the two tests in Fdt::from_ptr. -/

namespace M0.Dtb
open MachCSL M0.Rust

def byte (dt : File) (i : Nat) : BitVec 8 := BitVec.ofNat 8 (dt.byte i)

def fitsFor (b : BootConfig) (dt : File) : Bool := decide (Fdt.Accepts (byte dt) ∧
  (Fdt.word (byte dt) 1).toNat = dt.size ∧ dt.size ≤ b.dtbReserve ∧
  b.ram.contains b.dtb dt.size)

def fits := fitsFor bootConfig

theorem readableFor {b : BootConfig} {dt : File} (h : fitsFor b dt = true) :
    Fdt.Accepts (byte dt) ∧ 40 ≤ dt.size ∧ dt.size ≤ b.dtbReserve ∧ b.ram.contains b.dtb dt.size := by
  obtain ⟨ha, he, hs, hm⟩ := of_decide_eq_true h
  exact ⟨ha, he ▸ ha.size, hs, hm⟩

theorem readable {dt : File} (h : fits dt = true) :
    Fdt.Accepts (byte dt) ∧ 40 ≤ dt.size ∧ dtb.toNat + dt.size ≤ ramEnd := by
  obtain ⟨ha, he, _, hm⟩ := readableFor h
  exact ⟨ha, he, (bootConfig_supported.bank.contains hm).2⟩

/-- Decode one pair of big-endian 64-bit cells at a checked file offset.
The parser proof separately identifies the property read by OSTD. -/
def bankAt? (dt : File) (off : Nat) : Option RamBank :=
  let cell (i : Nat) :=
    let h := fun j => byte dt (i + j)
    (Fdt.word h 0 ++ Fdt.word h 1).toNat
  if off + 16 ≤ dt.size then some ⟨cell off, cell (off + 8)⟩ else none

end M0.Dtb
