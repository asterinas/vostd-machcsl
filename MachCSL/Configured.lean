import MachCSL.BootMemory
import MachCSL.BootRunFacts
import MachCSL.PlatformFacts

/-! Conditions for instantiating the hart transition relation. The
MMIO fabric and the PMA table of the generated Sail board are independent
constraints on a machine's physical bank. -/
namespace MachCSL
open LeanRV64D LeanRV64D.Functions

namespace MachineConfig

structure Valid (m : MachineConfig) : Prop where
  nonempty : 0 < m.harts
  representable : m.harts ≤ 2^64
  bank : m.ram.Valid
  aboveDevices : devBound ≤ m.ram.base

/-- Every implemented RAM byte must have RAM attributes in the reset
PMA table. A board exposing more RAM requires a matching Sail table. -/
structure SailCompatible (m : MachineConfig) : Prop extends m.Valid where
  pma : m.ram.Within (bankOfPMA ramRegion)

theorem reference : bootMachine.SailCompatible :=
  ⟨⟨by decide,by decide,bootRam_valid,by decide⟩, by
    rw [bootPMA_ram]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩

variable {m : MachineConfig}

theorem Valid.hid (h : m.Valid) (i : m.Hart) : (bootHid i).toNat = i.val :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.isLt h.representable)

theorem Valid.distinct (h : m.Valid) {i j : m.Hart} (he : bootHid i = bootHid j) : i = j :=
  Fin.ext (by rw [← h.hid i, ← h.hid j, he])

theorem Valid.noMMIO (h : m.Valid) {a : PAddr} {n : Nat}
    (hn : 0 < n) (hr : ramBytes a n m.ram) : ¬devBytes a n := by
  intro hd
  have hl := (hr 0 hn).1
  have he := of_decide_eq_true (hd 0 hn)
  exact Nat.not_lt_of_ge (Nat.le_trans h.aboveDevices hl) he

theorem SailCompatible.matching {m : MachineConfig} (h : m.SailCompatible)
    {a : PAddr} {n : Nat} (ha : m.ram.contains a n) (hn : 0 < n) (hp : n ≤ 4096) :
    matching_pma_region bootPMA (physaddr.Physaddr a) n = some ramRegion := by
  have hb := h.pma.contains ha
  rw [bootPMA_ram] at hb
  exact matching_pma_ram_page a n hb hn hp

/-- The loaded byte and the architectural hart ID refer to the same
indexed machine, for any initial register files admitting a reset. -/
theorem Valid.boot {s : MState m} {img : BootImage} (h : m.Valid)
    (hb : bootFacts img s) (i : m.Hart) (a : PAddr) (ha : m.ram.contains a 1) :
    (s.regs i .mhartid).toNat = i.val ∧
    s.mem.read (ifetchAgent i) (s.itv i) a = some (img.byte a.toNat) := by
  have hi := (bootFacts_resetRegsRun hb i).1 .mhartid (bootHid i) rfl
  rw [hi, h.hid, hb.readFor h.bank, ite_eq_left ha]
  exact ⟨rfl,rfl⟩

end MachineConfig
end MachCSL
