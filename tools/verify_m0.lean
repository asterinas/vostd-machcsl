import Lean
import M0

/- Invoke from the repository root with lake env lean tools/verify_m0.lean.
Read the file again at each invocation. No cached proof of an earlier ELF
is reused. Only file I/O and packing into numeral literals use the host. -/
open Lean Elab Term
open MachCSL

namespace M0.Artifact

private def embed (path : System.FilePath) : TermElabM Lean.Expr := do
  let bytes ← IO.FS.readBinFile path
  let file := File.pack bytes
  -- Round-trip every byte before embedding the packed literals.
  let chunks := file.chunks.toArray
  for i in [:bytes.size] do
    let x := chunks[i / chunkSize]! >>> (8 * (i % chunkSize))
    unless x % 256 == bytes[i]!.toNat do
      throwError "{path} literal packing mismatch at offset {i}"
  logInfo m!"{path} has {file.size} bytes"
  return mkApp2 (mkConst ``File.mk) (toExpr file.size) (toExpr file.chunks)

elab "m0_elf%" : term => embed ".lake/m0/m0.elf"

elab "m0_dtb%" : term => do
  let path : System.FilePath := ".lake/m0/virt.dtb"
  if ← path.pathExists then
    return mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``File) (← embed path)
  logInfo "No virt.dtb supplied. DTB-specific results remain conditional."
  return mkApp (mkConst ``Option.none [.zero]) (mkConst ``File)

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

theorem bss_code : Mapped.codeOK image Bss.rows = true := by decide +kernel

theorem bss_layout : image.bssLayoutOK = true := by decide +kernel

theorem linear_word : image.pte [] 0x80201800 = bootLeaf 0 := by decide +kernel

theorem rust_code : Mapped.codeOK image Rust.entryRows = true := by decide +kernel

theorem console_code : image.ConsoleCode :=
  ⟨prefix_code, switch_code, identity_word, high_word, bss_code, rust_code⟩

/-- The complete prefix up to the first debug-console ECALL. The first
iteration does not require any byte of BSS to be zero. -/
theorem iris_first_call {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
    ∃ f, image.handoff = some f ∧ HandoffReady f ∧ Rust.Preserved (firstRegs f) ∧
      ∀ bytes ra saved, image.firstCallBlock (GF := GF) ⟨0, by decide⟩ f bytes ra saved := by
  obtain ⟨f, hf, h⟩ := image.handoff_ready handoff
  exact ⟨f, hf, h, (first_args h).1, first_call_block image console_code _ f h⟩

theorem rust_layout : image.rustLayoutOK = true := by decide +kernel

theorem sbi_layout : image.sbiLayoutOK = true := by decide +kernel

theorem fdt_layout : image.fdtLayoutOK = true := by decide +kernel

theorem sbi_code : Mapped.codeOK image Sbi.rows = true := by decide +kernel

theorem after_code : Mapped.codeOK image Rust.afterRows = true := by decide +kernel

theorem fdt_code : Mapped.codeOK image Rust.Fdt.rows = true := by decide +kernel

theorem service_handoff : Sbi.check image = true := by decide +kernel

theorem checkedCode : image.FdtCode := ⟨console_code, sbi_code, after_code, fdt_code⟩

theorem checkedLayout : image.FdtLayout :=
  ⟨fits, layout, bss_layout, linear_word, rust_layout, sbi_layout, fdt_layout⟩

/-- The handler bytes are part of the physical image. There is no
unproved service assumption in this specialization. -/
theorem iris_fdt {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (data : Rust.Fdt.Header) (ha : Rust.Fdt.Accepts data) (σ : MState)
    (hb : bootFacts (image.fallbackBoot data) σ) :
    ∃ f, image.handoff = some f ∧ HandoffReady (Sbi.install f Sbi.vector) ∧
      image.fallbackBlock (GF := GF) ⟨0, by decide⟩ (Sbi.install f Sbi.vector) data σ := by
  obtain ⟨f, hf, h, hx⟩ := Sbi.handoff image service_handoff
  exact ⟨f, hf, Sbi.installed h _, fallback_block image checkedCode checkedLayout _ f h hx data ha σ hb⟩

def deviceTree : Option File := m0_dtb%

theorem header_checks : deviceTree.all Dtb.fits = true := by decide +kernel

theorem iris_qemu_header {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (σ : MState)
    (hb : bootFacts (image.fallbackBoot (Dtb.byte dt)) σ) :
    ∃ f, image.handoff = some f ∧ HandoffReady (Sbi.install f Sbi.vector) ∧
      image.fallbackBlock (GF := GF) ⟨0, by decide⟩ (Sbi.install f Sbi.vector) (Dtb.byte dt) σ := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact iris_fdt _ (Dtb.readable hh).1 σ hb

theorem copy_code : Mapped.codeOK image Copy.rows = true := by decide +kernel

theorem post_code : Mapped.codeOK image Rust.PostFdt.rows = true := by decide +kernel
theorem post_layout : image.postFdtLayoutOK = true := by decide +kernel
theorem early_layout : image.earlyLayoutOK = true := by decide +kernel
theorem chosen_code : Mapped.codeOK image Early.chosenRows = true := by decide +kernel
theorem publish_code : Mapped.codeOK image Publish.rows = true := by decide +kernel
theorem chosen_layout : image.codeLayout Early.chosenRows = true := by decide +kernel
theorem publish_layout : image.codeLayout Publish.rows = true := by decide +kernel

def chosenInput (dt : File) : Bool :=
  Early.headerOK (Dtb.byte dt) &&
  Early.inputOK (Early.roBytes image) (fun i => Dtb.byte dt (40 + i))

theorem chosen_checks : deviceTree.all chosenInput = true := by decide +kernel

/-- Start the fixed reset image from the concrete CPU 0 power-on state.
The first 23 instructions install the firmware handoff and trap vector. -/
theorem iris_reset {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (data : Rust.Fdt.Header) (ha : Rust.Fdt.Accepts data) (g : GState) :
    Reset.fdtPrefix (GF := GF) image data (bootWitness (Reset.boot image data) g).m :=
  Reset.witness_fdt image checkedCode checkedLayout data ha g

theorem iris_post {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (data : Rust.Fdt.Header) (ha : Rust.Fdt.Accepts data) (g : GState) :
    Reset.postPrefix (GF := GF) image data (bootWitness (Reset.boot image data) g).m :=
  Reset.witness_post image checkedCode checkedLayout post_code post_layout data ha g

/-- The optional DTB is read and checked independently of the candidate
trace generator. The same bytes are supplied to all phases of the WP. -/
theorem iris_chosen {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.chosenPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  have hi := chosen_checks
  rw [hdt, Option.all_some] at hh
  rw [hdt, Option.all_some, chosenInput, Bool.and_eq_true] at hi
  exact Reset.witness_chosen image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1
    ⟨hi.1, hi.2, chosen_code, chosen_layout, early_layout⟩ g

theorem extra_code : Mapped.codeOK image Reset.additional = true := by decide +kernel
theorem extra_layout : image.codeLayout Reset.additional = true := by decide +kernel

def argsInput (dt : File) : Bool :=
  Args.inputOK (Early.roBytes image) (fun i => Dtb.byte dt (40 + i))

theorem args_checks : deviceTree.all argsInput = true := by decide +kernel

/-- The next PC is the entry to parse_memory_regions. The DTB, stack,
FDT words and RAM outside the checked windows remain in the postcondition. -/
theorem iris_regions {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.regionPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  have hi := chosen_checks
  have hx := args_checks
  rw [hdt, Option.all_some] at hh hx
  rw [hdt, Option.all_some, chosenInput, Bool.and_eq_true] at hi
  exact Reset.witness_regions image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1
    ⟨⟨hi.1, hi.2, chosen_code, chosen_layout, early_layout⟩, hx, extra_code, extra_layout⟩ g

run_cmd do
  for name in [``loadable, ``loaded, ``fits, ``entry, ``word, ``initial_read, ``iris_entry,
               ``first_step, ``checks, ``store, ``mappings, ``paged, ``high_word, ``jump,
               ``high_page_intro, ``iris_high, ``handoff, ``prefix_code, ``switch_code,
               ``identity_word, ``separated, ``layout, ``initial_windows, ``exit_agrees, ``iris_boot,
               ``bss_code, ``bss_layout, ``linear_word, ``rust_code, ``console_code,
               ``toConsole_count, ``Bss.allBytes, ``first_args, ``iris_first_call,
               ``service_handoff, ``checkedCode, ``checkedLayout, ``fdt_count, ``Sbi.text,
               ``Sbi.fallback_service, ``iris_fdt, ``header_checks, ``iris_qemu_header,
               ``copy_code, ``Copy.memcpy, ``Copy.info, ``post_code, ``post_layout,
               ``early_layout, ``chosen_code, ``publish_code, ``chosen_layout,
               ``publish_layout, ``chosen_checks, ``Early.chosenFromCaller, ``Early.chosenCounts,
               ``Early.chosenVisited, ``chosen_count, ``Reset.post_count, ``iris_reset, ``iris_post,
               ``iris_chosen, ``Publish.publish, ``Publish.count, ``extra_code, ``extra_layout,
               ``args_checks, ``Args.counts, ``Args.extra_visited, ``Args.path, ``Regions.call,
               ``region_count, ``iris_regions] do
    let deps ← Lean.collectAxioms name
    if deps.contains ``sorryAx then
      throwError "{name} depends on sorryAx"
    let external := deps.filter fun n => n.toString.startsWith "LeanRV64D.riscv_"
    logInfo m!"{name} checked ({deps.size} axioms, {external.size} Sail externs)"

end M0.Artifact
