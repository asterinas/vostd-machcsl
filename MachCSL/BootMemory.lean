import MachCSL.Lang

namespace MachCSL

variable {image : BootImage} {σ : MState}

/-- Power-on gives each RAM byte a single timestamp-zero history.
Addresses outside RAM have no history, even if the loader supplied a byte. -/
theorem bootFacts.history (h : bootFacts image σ) (pa : PAddr) :
    σ.mem[pa]? = if inRam pa 1 then some [⟨0, 0, image.byte pa.toNat⟩] else none := by
  rw [h.1, imgFlat_get?, bootImage_get?]
  split <;> rfl

/-- All agents, including instruction fetch, see the same initial RAM bytes. -/
theorem bootFacts.read (h : bootFacts image σ) (agent : Agent) (view : Nat) (pa : PAddr) :
    σ.mem.read agent view pa = if inRam pa 1 then some (image.byte pa.toNat) else none := by
  unfold FlatMem.read
  rw [h.history]
  split
  · exact Hist.read_cons_visible agent view _ [] (HEnt.visible_of_le _ _ _ (Nat.zero_le _))
  · rfl

end MachCSL
