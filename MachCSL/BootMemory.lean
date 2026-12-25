import MachCSL.Lang

namespace MachCSL

variable [platform : Board]

variable {image : BootImage} {σ : MState}

/-- Power-on gives each RAM byte a single timestamp-zero history.
Addresses outside RAM have no history, even if the loader supplied a byte. -/
theorem bootFacts.historyFor (bank : machine.ram.Valid) (h : bootFacts image σ) (pa : PAddr) :
    σ.mem[pa]? = if machine.ram.contains pa 1 then some [⟨0, 0, image.byte pa.toNat⟩] else none := by
  rw [h.1, RamBank.imgFlat_get?, RamBank.bootImage_get? _ bank]
  split <;> rfl

/-- All agents, including instruction fetch, see the same initial RAM bytes. -/
theorem bootFacts.readFor (bank : machine.ram.Valid) (h : bootFacts image σ) (agent : Agent) (view : Nat) (pa : PAddr) :
    σ.mem.read agent view pa = if machine.ram.contains pa 1 then some (image.byte pa.toNat) else none := by
  unfold FlatMem.read
  rw [h.historyFor bank]
  split
  · exact Hist.read_cons_visible agent view _ [] (HEnt.visible_of_le _ _ _ (Nat.zero_le _))
  · rfl

theorem bootFacts.history {s : MState} (h : bootFacts image s) (pa : PAddr) :
    s.mem[pa]? = if inRam pa 1 then some [⟨0, 0, image.byte pa.toNat⟩] else none :=
  h.historyFor bootRam_valid pa

theorem bootFacts.read {s : MState} (h : bootFacts image s) (agent : Agent) (view : Nat) (pa : PAddr) :
    s.mem.read agent view pa = if inRam pa 1 then some (image.byte pa.toNat) else none :=
  h.readFor bootRam_valid agent view pa

end MachCSL
