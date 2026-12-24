import Lean
import M0

/- Invoke from the repository root with lake env lean tools/verify_m0.lean.
Read the file again at each invocation. No cached proof of an earlier ELF
is reused. Only file I/O and packing into numeral literals use the host. -/
open Lean Elab Term
open MachCSL

namespace M0.Artifact

elab "m0_elf%" : term => do
  let bytes ← IO.FS.readBinFile ".lake/m0/m0.elf"
  let file := File.pack bytes
  -- Round-trip every byte before embedding the packed literals.
  let chunks := file.chunks.toArray
  for i in [:bytes.size] do
    let x := chunks[i / chunkSize]! >>> (8 * (i % chunkSize))
    unless x % 256 == bytes[i]!.toNat do
      throwError "M0 literal packing mismatch at offset {i}"
  logInfo m!"M0 ELF has {file.size} bytes"
  return mkApp2 (mkConst ``File.mk) (toExpr file.size) (toExpr file.chunks)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def elf : File := m0_elf%

theorem loadable : elf.load.isSome = true := by decide +kernel

def image : Image := elf.load.get loadable

theorem loaded : elf.load = some image := (Option.some_get loadable).symm

theorem entry : image.entry = 0x80200000 := by decide +kernel

theorem word : image.word image.entry = 0x00000297#32 := by decide +kernel

/-- The initial MachCSL memory supplies exactly the ELF entry bytes to
an instruction-fetch agent. The SBI handoff is a separate assumption. -/
theorem initial_read (g : GState) (cpu : CPU) :
    (bootWitness image.boot g).m.mem.readBytes (ifetchAgent cpu) 0
      (BitVec.ofNat 64 image.entry) 4 (image.word image.entry) := by
  have hb := (bootShape_bootWitness image.boot g).2.2.1
  rw [word, entry]
  intro j hj
  rw [hb.read]
  match j with
  | 0 | 1 | 2 | 3 => decide +kernel
  | _ + 4 => omega

/-- Instantiate the Iris rule with the actual ELF, independently of
the concrete hart chosen by the Sail cycle test. -/
theorem iris_entry {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF]
    (cpu : CPU) (dq : Iris.DFrac) (c : MConf) (R : RegMap) :
    decodesAll32 (GF := GF) (image.word image.entry) auipcT0 ∧
    execSpecPP (GF := GF) cpu dq .Supervisor c .Supervisor c auipcT0
      0x80200000#64 0x80200004#64 0x80200004#64 (gprFile cpu R)
      (gprFile cpu (R.set 5#5 0x80200000#64)) := by
  have h := entry_rule (GF := GF) image word cpu dq c R
  simp only [entry] at h ⊢
  exact h

theorem fits : image.fits = true := by decide +kernel

theorem first_step : image.firstStep = true := by decide +kernel

theorem checks : image.bootChecks = true := by decide +kernel

theorem store : image.firstStore = true := by decide +kernel

theorem mappings : image.mappingsOK = true := by decide +kernel

theorem paged : image.switchOK = true := by decide +kernel

theorem high_word : image.word highPA.toNat = 0x0002e297#32 := by decide +kernel

theorem jump : image.jumpOK = true := by decide +kernel

/-- The actual checkpoint supplies the pure premises for the first high
instruction. Ownership of the observed resources remains an Iris premise. -/
theorem iris_high {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (dq : Iris.DFrac) (R : RegMap) :
    ∃ t f, image.afterJump = some (t, f) ∧ JumpReady t f ∧
      image.jumpStep (GF := GF) t f cpu dq R := by
  obtain ⟨t, f, he, hr⟩ := image.jump_ready jump
  exact ⟨t, f, he, hr, high_step_from_jump image high_word t f hr cpu dq R⟩

theorem handoff : image.handoffOK = true := by decide +kernel

theorem prefix_code : Bare.matchesELF image Bare.entryPC Bare.prefixRows = true := by decide +kernel

theorem switch_code : Switch.codeOK image Switch.rows = true := by decide +kernel

theorem identity_word : image.pte [] 0x80201000 = bootLeaf 0 := by decide +kernel

theorem layout : image.layoutOK = true := by decide +kernel

theorem initial_windows (σ : MState) (hb : bootFacts image.boot σ) (agent : Agent) (view : Nat) :
    (∀ pc ∈ fetchPCs, σ.mem.readBytes agent view pc 4 (image.word pc.toNat)) ∧
    (∀ a ∈ ownedWords, σ.mem.readBytes agent view a 8 (image.pte [] a)) :=
  image.boot_reads layout σ hb agent view

theorem exit_agrees : ∃ initial t out, image.handoff = some initial ∧
    image.afterSwitch = some (t, out) ∧ ExitMatches initial out :=
  image.exit_matches (by decide +kernel)

/-- One Iris block on hart zero. All intermediate PCs, register updates,
stores, and the resources for the high instruction come from the proof. -/
theorem iris_boot {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
    ∃ f, image.handoff = some f ∧ HandoffReady f ∧
      image.bootBlock (GF := GF) ⟨0, by decide⟩ f := by
  obtain ⟨f, hf, h⟩ := image.handoff_ready handoff
  exact ⟨f, hf, h, boot_block image _ f h prefix_code switch_code identity_word high_word⟩

run_cmd do
  for name in [``loadable, ``loaded, ``fits, ``entry, ``word, ``initial_read, ``iris_entry,
               ``first_step, ``checks, ``store, ``mappings, ``paged, ``high_word, ``jump,
               ``high_page_intro, ``iris_high, ``handoff, ``prefix_code, ``switch_code,
               ``identity_word, ``separated, ``layout, ``initial_windows, ``exit_agrees, ``iris_boot] do
    let deps ← Lean.collectAxioms name
    if deps.contains ``sorryAx then
      throwError "{name} depends on sorryAx"
    let external := deps.filter fun n => n.toString.startsWith "LeanRV64D.riscv_"
    logInfo m!"{name} checked ({deps.size} axioms, {external.size} Sail externs)"

end M0.Artifact
