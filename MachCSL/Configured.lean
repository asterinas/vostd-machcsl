import MachCSL.BootMemory
import MachCSL.BootRunFacts
import MachCSL.PlatformFacts

/-! The hart transition relation, memory contents and Sail PMA lookup
all use the same bank and hart numbering. -/
namespace MachCSL
open LeanRV64D LeanRV64D.Functions

namespace MachineConfig

variable {m : MachineConfig}

theorem Valid.hid (h : m.Valid) (i : m.Hart) : (bootHid i).toNat = i.val :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.isLt h.representable)

theorem Valid.distinct (h : m.Valid) {i j : m.Hart} (he : bootHid i = bootHid j) : i = j :=
  Fin.ext (by rw [← h.hid i, ← h.hid j, he])

theorem SailCompatible.matching (h : m.SailCompatible)
    {a : PAddr} {n : Nat} (ha : m.ram.contains a n) (hn : 0 < n) (hp : n ≤ 4096) :
    matching_pma_region (pmaFor m.ram) (physaddr.Physaddr a) n = some (ramRegionFor m.ram) := by
  letI : Board := ⟨m,h⟩
  exact matching_pma_ram_page a n ha hn hp

variable [platform : Board]

theorem Valid.noMMIO (h : machine.Valid) {a : PAddr} {n : Nat}
    (hn : 0 < n) (hr : ramBytes a n) : ¬devBytes a n := by
  intro hd
  have hl := (hr 0 hn).1
  have he := of_decide_eq_true (hd 0 hn)
  exact Nat.not_lt_of_ge (Nat.le_trans h.aboveDevices hl) he

/-- The loaded byte and the architectural hart ID refer to the same
indexed machine, for any initial register files admitting a reset. -/
theorem Valid.boot {s : MState} {img : BootImage} (h : machine.Valid)
    (hb : bootFacts img s) (i : CPU) (a : PAddr) (ha : machine.ram.contains a 1) :
    (s.regs i .mhartid).toNat = i.val ∧
    s.mem.read (ifetchAgent i) (s.itv i) a = some (img.byte a.toNat) := by
  have hi := (bootFacts_resetRegsRun hb i).1 .mhartid (bootHid i) rfl
  rw [hi, h.hid, hb.readFor h.bank, ite_eq_left ha]
  exact ⟨rfl,rfl⟩

end MachineConfig

/-- The actual PMA register of each booted hart covers this RAM access. -/
theorem bootFacts.pma_match [platform : Board] {img : BootImage} {s : MState}
    (hb : bootFacts img s) (cpu : CPU) {a : PAddr} {n : Nat}
    (ha : machine.ram.contains a n) (hn : 0 < n) (hp : n ≤ 4096) :
    matching_pma_region (s.regs cpu .pma_regions) (physaddr.Physaddr a) n = some ramRegion := by
  rw [(bootFacts_resetRegsRun hb cpu).1 .pma_regions bootPMA rfl]
  exact matching_pma_ram_page a n ha hn hp

end MachCSL
