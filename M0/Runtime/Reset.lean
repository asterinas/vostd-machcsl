import M0.Runtime.Entry
import M0.Boot.Firmware.ResetMemory

/-! Use the same powered-on machine for the reset stub and the linked
kernel. Only this particular firmware has a fixed reset vector and
instruction encoding constraints on the two arguments. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

variable {dt : File} {pa : PAddr} {fw : Nat}

section
variable {m : MachineConfig} (i : Input m dt pa fw) (k : Fin i.config.harts) (a : Reset.Args)

/-- Check the bytes of the firmware and relate the immediates to the
selected hardware hart and the physical placement of the input blob. -/
structure Stub : Prop where
  id : a.hid = bootHid (i.hart k)
  address : a.blob = pa
  reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor
  program : a.fits Reset.pc a.program = true
  handler : a.fits Reset.vector Sbi.fallbackWords = true

theorem Stub.expand {i : Input m dt pa fw} {k : Fin i.config.harts} {a : Reset.Args}
    (h : i.Stub k a) (target : MachineConfig) (cores : m.harts ≤ target.harts)
    (bank : m.ram.Within target.ram) : (i.expand target cores bank).Stub k a :=
  ⟨h.id, h.address, h.reserved, h.program, h.handler⟩

theorem overlayInstalled (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (img : Image) (firmware : BootImage) :
    a.Installed (i.initial img (a.overlay firmware)) := by
  intro p hp
  have hd : i.config.kernelFloor < i.config.dtb.toNat := i.supported.valid.reserved.1
  rw [i.address] at hd
  simp only [initial, ite_eq_right (show ¬ (pa.toNat ≤ p ∧ p < pa.toNat + dt.size) by omega),
    ite_eq_right (show ¬ (i.config.kernelFloor ≤ p ∧ p < pa.toNat) by omega)]
  exact a.installed firmware p hp

theorem installed (h : i.Stub k a) (img : Image) (firmware : BootImage) :
    a.Installed (i.initial img (a.overlay firmware)) :=
  i.overlayInstalled a h.reserved img firmware

end

variable [platform : Board] (i : Input machine dt pa fw) (k : Fin i.config.harts) (a : Reset.Args)

theorem handoff (h : i.Stub k a) {f : RegFile} (hs : Reset.Seed f) :
    i.Handoff k (Reset.landAt a.hid a.blob f) := by
  unfold Handoff
  rw [← h.id, ← h.address]
  exact hs.handoffAt _ _

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Keep the low memory below the linked kernel out of the kernel pool.
Firmware may own any part of this area. No handler location is fixed by this cut. -/
def kernelRAM := afterBss.takeRange 0 Bare.entryPC.toNat

omit [CurCtx] in
theorem kernelRAM_afterStub (real : BootImage) :
    real.pool (afterBss.takeRange Reset.pc Reset.size).free ⊢@{IProp GF} real.pool kernelRAM.free := by
  apply real.pool_restrict
  intro p hp
  change bssSpare p ∧ (p < 0 ∨ 0 + Bare.entryPC.toNat ≤ p) at hp
  exact ⟨hp.1,Or.inr (Nat.le_trans (show Reset.pc.toNat + Reset.size ≤ Bare.entryPC.toNat by decide +kernel)
    (by omega))⟩

def stubRest (f : RegFile) : IProp GF := iprop%
  Reset.words Reset.vector Sbi.fallbackWords ∗
  Reset.trapsAt (i.hart k) (Reset.landAt a.hid a.blob f) ∗ unusedRegs (i.hart k) f

def resetRest (real : BootImage) (f : RegFile) : IProp GF := iprop%
  real.pool kernelRAM.free ∗ i.stubRest k a f

def resetPrefix (real : BootImage) (σ : MState) : Prop :=
  let cpu := i.hart k
  let f := σ.regs cpu
  let land := Reset.landAt a.hid a.blob f
  memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) cpu) f ∗ ctxTok cpu curCtx ∗
    resumeAt cpu (bootConfS land) Bss.rustPC (i.rustState k land (i.resetRest k a real f))
    ⊢ wpLoop (GF := GF) cpu

/-- A single WP prefix from machine-mode reset to the first Rust PC.
Both the memory and registers come from the supplied power-on state. -/
theorem fromReset [Reset.StubWindow] (h : i.Stub k a)
    (img : Image) (hc : Assembly img) (fits : img.fits i.config = true)
    (firmware : BootImage) (σ : MState)
    (hb : bootFacts (i.initial img (a.overlay firmware)) σ)
    (hs : Reset.Seed (σ.regs (i.hart k))) :
    i.resetPrefix (GF := GF) k a (i.initial img (a.overlay firmware)) σ := by
  let real := i.initial img (a.overlay firmware)
  let cpu := i.hart k
  let f := σ.regs cpu
  let land := Reset.landAt a.hid a.blob f
  have hm := img.init_bssMemory (GF := GF) hc.layout hc.bssLayout hc.linear
    (i.loaded img (a.overlay firmware) fits) σ hb
  have hprog := a.reserve (GF := GF) real afterBss (i.installed k a h img firmware)
    h.program h.handler
  rw [show afterBss.free = bssSpare from rfl] at hprog
  have hr := Reset.handoffAt (GF := GF) cpu a f hs (bootFacts_resetRegsRun hb cpu)
  have hp := i.toRust (GF := GF) k land (i.handoff k a h hs) img hc (i.resetRest k a real f)
  unfold resetPrefix
  iintro ⟨Hm, Hr, HT, HΦ⟩
  iapply wpLoop_bupd
  imod hm $$ Hm with ⟨Hboot, Hb, Hdata, Hl, Hpool⟩
  imod hprog $$ Hpool with ⟨Hcode, Hhandler, Hpool⟩
  imodintro
  iapply hr
  iframe Hcode Hr HT
  iintro Hstart Htrap Hunused
  iapply hp
  iframe Hboot Hb Hdata Hl Hstart HΦ
  unfold resetRest stubRest
  icases kernelRAM_afterStub (GF := GF) real $$ Hpool with Hpool
  iframe Hpool Hhandler Htrap Hunused

/-- One actual power-on state, its WP and the two concrete ABI values
at the Rust continuation. No independent register seed is assumed. -/
def bootToRust (img : Image) : Prop :=
  ∀ (firmware : BootImage) (g : GState),
    let real := i.initial img (a.overlay firmware)
    let state := bootWitness real g
    let f := Reset.landAt a.hid a.blob (state.m.regs (i.hart k))
    let r := Bss.rustRegs (handoffRegs f)
    bootShape real g state ∧ i.resetPrefix (GF := GF) k a real state.m ∧
    (r.get 10).toNat = i.resources.ids.get k ∧ r.get 11 = pa

theorem witness [Reset.StubWindow] (h : i.Stub k a) (img : Image)
    (hc : Assembly img) (fits : img.fits i.config = true) :
    i.bootToRust (GF := GF) k a img := by
  intro firmware g
  have hb := bootShape_bootWitness (i.initial img (a.overlay firmware)) g
  have hs := Reset.witnessAt (i.hart k)
  exact ⟨hb, i.fromReset k a h img hc fits firmware _ hb.2.2.1 hs,
    i.rustArgs k _ (i.handoff k a h hs)⟩

end M0.Runtime.Input
