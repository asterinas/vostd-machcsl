import M0.Memory.Init.InitMem
import M0.Runtime.Input

/-! The boot image for a runtime configuration keeps firmware below
the kernel and overlays only the supplied DTB at its physical address.
These are properties of memory at reset, before any firmware steps. -/
namespace M0.Runtime.Input
open MachCSL

variable {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat} (i : Input m dt pa fw)

def initial (img : Image) (firmware : BootImage) : BootImage where
  byte p :=
    if pa.toNat ≤ p ∧ p < pa.toNat + dt.size then BitVec.ofNat 8 (dt.byte (p - pa.toNat))
    else if i.config.kernelFloor ≤ p ∧ p < pa.toNat then img.boot.byte p
    else firmware.byte p

theorem loaded (img : Image) (firmware : BootImage) (fits : img.fits i.config = true) :
    img.Loaded (i.initial img firmware) := by
  simp only [Image.fits, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, i.address] at fits
  intro seg hs p lo hi
  have := fits seg hs
  unfold initial
  simp only [ite_eq_right (show ¬(pa.toNat ≤ p ∧ p < pa.toNat + dt.size) by omega),
    ite_eq_left (show i.config.kernelFloor ≤ p ∧ p < pa.toNat by omega)]

theorem blob (img : Image) (firmware : BootImage) (j : Nat) (hj : j < dt.size) :
    (i.initial img firmware).byte (pa.toNat + j) = BitVec.ofNat 8 (dt.byte j) := by
  simp [initial,hj]

theorem segment [platform : Board] (i : Input machine dt pa fw)
    (img : Image) (firmware : BootImage) (fits : img.fits i.config = true)
    (hm : machine.Valid) {s : MState} (hb : bootFacts (i.initial img firmware) s)
    (cpu : CPU) (seg : Segment) (hs : seg ∈ img.segments)
    (p : PAddr) (lo : seg.pa ≤ p.toNat) (hi : p.toNat < seg.pa + seg.memsz) :
    s.mem.read (ifetchAgent cpu) (s.itv cpu) p = some (img.boot.byte p.toNat) := by
  have eq := i.loaded img firmware fits seg hs p.toNat lo hi
  simp only [Image.fits, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, i.address] at fits
  have h := fits seg hs
  have hp := i.placement
  have hr : machine.ram.contains p 1 := by
    apply i.supported.bank.contains
    change i.resources.ram.base ≤ p.toNat ∧ p.toNat + 1 ≤ i.resources.ram.limit
    change i.resources.ram.base + fw ≤ seg.pa ∧ _ at h
    omega
  rw [hb.readFor hm.bank,ite_eq_left hr,eq]

/-- A single power-on witness for the complete image, every described
hart and every byte. A valid hardware configuration and a fitting ELF
suffice. No assumption about the kernel's parser result is needed. -/
theorem powerOn [platform : Board] (i : Input machine dt pa fw)
    (img : Image) (firmware : BootImage) (fits : img.fits i.config = true)
    (hm : machine.Valid) (g : GState) :
    ∃ g' : GState, bootShape (i.initial img firmware) g g' ∧
      (∀ cpu : Fin i.config.harts,
        (g'.m.regs (i.hart cpu) .mhartid).toNat = i.resources.ids.get cpu ∧
        ∀ j, j < dt.size →
          g'.m.mem.read (hartAgent (i.hart cpu)) (g'.m.tv (i.hart cpu)) (pa + BitVec.ofNat 64 j) =
            some (BitVec.ofNat 8 (dt.byte j))) ∧
      ∀ cpu : CPU, ∀ seg ∈ img.segments, ∀ p : PAddr,
        seg.pa ≤ p.toNat → p.toNat < seg.pa + seg.memsz →
        g'.m.mem.read (ifetchAgent cpu) (g'.m.itv cpu) p = some (img.boot.byte p.toNat) := by
  have h := bootShape_bootWitness (i.initial img firmware) g
  have hb := h.2.2.1
  refine ⟨_,h,?_,i.segment img firmware fits hm hb⟩
  intro cpu
  have hp : 0 < dt.size := Nat.lt_of_lt_of_le (by decide : 0 < 40) i.supported.valid.header
  exact ⟨(i.boot hm hb cpu 0 hp (i.blob img firmware)).1,
    fun j hj => (i.boot hm hb cpu j hj (i.blob img firmware)).2⟩

end M0.Runtime.Input
