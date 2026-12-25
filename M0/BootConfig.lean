import MachCSL.MachineConfig

/-! Memory visible to the booting kernel, separate from the machine's
physical bank. The low reservation holds firmware. The flattened device
tree is placed at the start of the high reservation. -/
namespace M0
open MachCSL

structure BootConfig where
  ram : RamBank
  harts : Nat
  firmwareBytes : Nat
  dtbReserve : Nat
  dtbBytes : Nat
  deriving DecidableEq, Repr

namespace BootConfig

def kernelFloor (b : BootConfig) := b.ram.base + b.firmwareBytes
def dtbStart (b : BootConfig) := b.ram.limit - b.dtbReserve
def dtb (b : BootConfig) := BitVec.ofNat 64 b.dtbStart
def base (b : BootConfig) := BitVec.ofNat 64 b.ram.base
def bytes (b : BootConfig) := BitVec.ofNat 64 b.ram.size
def limit (b : BootConfig) := BitVec.ofNat 64 b.ram.limit
def blobBytes (b : BootConfig) := BitVec.ofNat 64 b.dtbBytes

/-- The current early boot code uses one representable end pointer,
4 KiB pages and one contiguous RAM tuple. -/
structure Valid (b : BootConfig) : Prop where
  hartsPos : 0 < b.harts
  basePage : b.ram.base % 4096 = 0
  sizePage : b.ram.size % 4096 = 0
  top : b.ram.limit < 2^64
  room : b.firmwareBytes + b.dtbReserve < b.ram.size
  aligned : b.dtbReserve % 4096 = 0
  header : 40 ≤ b.dtbBytes
  blob : b.dtbBytes ≤ b.dtbReserve

structure SupportedBy (b : BootConfig) (m : MachineConfig) : Prop where
  valid : b.Valid
  harts : b.harts ≤ m.harts
  bank : b.ram.Within m.ram

theorem Valid.bank {b : BootConfig} (h : b.Valid) : b.ram.Valid :=
  ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h.room, Nat.le_of_lt h.top⟩

theorem Valid.dtb_toNat {b : BootConfig} (h : b.Valid) : b.dtb.toNat = b.dtbStart := by
  have ht := h.top
  rw [dtb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold dtbStart; omega)]

theorem Valid.reserved {b : BootConfig} (h : b.Valid) :
    b.kernelFloor < b.dtb.toNat ∧ b.dtb.toNat + b.dtbReserve = b.ram.limit ∧
    b.ram.contains b.dtb b.dtbBytes := by
  have hr := h.room
  have hs := h.blob
  unfold RamBank.contains
  rw [h.dtb_toNat]
  unfold kernelFloor dtbStart RamBank.limit
  omega

theorem SupportedBy.dtb_ram {b : BootConfig} {m : MachineConfig} (h : b.SupportedBy m) :
    m.ram.contains b.dtb b.dtbBytes :=
  h.bank.contains h.valid.reserved.2.2

end BootConfig

/-- Selected QEMU fixture. Keep artifact-specific sizes here. -/
def bootConfig : BootConfig := ⟨bootMachine.ram, 1, 0x200000, 0x200000, 0x10f6⟩

theorem bootConfig_supported : bootConfig.SupportedBy bootMachine :=
  ⟨by constructor <;> decide, by decide, ⟨Nat.le_refl _,Nat.le_refl _⟩⟩

def dtb := bootConfig.dtb

end M0
