import MachCSL.Tactic.Elf
import MachCSL.Binary.Embed
import Lean
import M0

/- Invoke from the repository root with lake env lean tools/verify_m0.lean.
Read the file again at each invocation. No cached proof of an earlier ELF
is reused. Only file I/O and packing into numeral literals use the host. -/
open Lean Elab Term
open MachCSL

namespace M0.Artifact

elab "m0_dtb%" : term => do
  let path : System.FilePath := ".lake/m0/virt.dtb"
  if ← path.pathExists then
    return mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``File) (← MachCSL.Binary.embed path)
  logInfo "No virt.dtb supplied. DTB-specific results remain conditional."
  return mkApp (mkConst ``Option.none [.zero]) (mkConst ``File)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def elf : File := binary_file% ".lake/m0/m0.elf"

theorem loadable : elf.load.isSome = true := by decide +kernel

def image : Image := elf.load.get loadable

theorem loaded : elf.load = some image := (Option.some_get loadable).symm

/-- RAM size changes do not change the loaded segments of this ELF.
These checks do not assume another reset stub or another device tree. -/
theorem relimit :
    let smaller : BootConfig := { bootConfig with ram := ⟨bootConfig.ram.base, 64 * 1024 * 1024⟩ }
    let larger : BootConfig := { bootConfig with ram := ⟨bootConfig.ram.base, 256 * 1024 * 1024⟩ }
    File.loadFor elf smaller = some image ∧ image.fits smaller = true ∧
    File.loadFor elf larger = some image ∧ image.fits larger = true := by
  exact ⟨by kernel_rfl,by decide +kernel,by kernel_rfl,by decide +kernel⟩

theorem symbols : image.checkSymbols KA.bindings = true := by decide +kernel

theorem kernel_layout : KA.linked.matchesImage image = true := by decide +kernel

/-- Every BSS byte is in the zero-fill tail of a writable PT_LOAD.
The clearing loop itself works for arbitrary previous contents. -/
theorem bss_zero (p : Nat) (hl : (KA.linked.phys KA.bssStart).toNat ≤ p)
    (hu : p < (KA.linked.phys KA.bssStart).toNat + KA.linked.bssSize) :
    image.boot.byte p = 0 := by
  apply KernelLayout.zero kernel_layout p hl hu
  decide +kernel

theorem entry : image.entry = 0x80200000 := by decide +kernel

/-- Exercise the direct ELF frontend on the complete Bare prefix. Every
other offline row is independently matched to this image below. -/
def livePrefix : List Binary.Row := elf_rows% image [KA._start, Bare.fencePC]

theorem live_prefix : livePrefix = Bare.prefixRows := by rfl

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

theorem high_word : image.word highPA.toNat = highRow.word := by decide +kernel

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

theorem identity_word : image.pte [] KA.rootPageTable = bootLeaf 0 := by decide +kernel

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

theorem linear_word : image.pte [] (KA.rootPageTable + 0x800) = bootLeaf 0 := by decide +kernel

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

/-- The fixed-offset reads used by the trace must agree with the
independent structure traversal, including the enabled hart list. -/
theorem dram_config : deviceTree.all (fun dt =>
    dt.size == bootConfig.dtbBytes &&
    Dtb.bankAt? dt (40 + Regions.Dram.memoryReg.off) == some bootConfig.ram &&
    decide (Runtime.discover dt = some ⟨bootConfig.ram,[0]⟩)) = true := by
  decide +kernel

theorem resources (dt : File) (hdt : deviceTree = some dt) :
    dt.size = bootConfig.dtbBytes ∧ Runtime.discover dt = some ⟨bootConfig.ram,[0]⟩ := by
  have h := dram_config
  rw [hdt] at h
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.2⟩

def runtime (dt : File) (hdt : deviceTree = some dt) :
    Runtime.Input bootMachine dt bootConfig.dtb bootConfig.firmwareBytes where
  resources := ⟨bootConfig.ram,[0]⟩
  decoded := (resources dt hdt).2
  placement := by decide
  distinct := by decide
  present := by simp
  supported := by
    unfold Runtime.Resources.config
    rw [(resources dt hdt).1]
    exact bootConfig_supported

theorem runtime_config (dt : File) (hdt : deviceTree = some dt) :
    (runtime dt hdt).config = bootConfig := by
  unfold Runtime.Input.config runtime Runtime.Resources.config
  rw [(resources dt hdt).1]
  dsimp only
  decide +kernel

/-- Reuse the ELF checks above for the runtime boot proof. -/
theorem linked_console : Runtime.Console image :=
  ⟨⟨entry, prefix_code, switch_code, identity_word, high_word, bss_code, layout, bss_layout,
    linear_word⟩, rust_code, rust_layout⟩

/-- One linked ELF on any machine covering its bootstrap mapping.
The caller supplies the actual DTB and placement. -/
theorem boot_on_board [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw)
    (k : Fin i.config.harts) (a : Reset.Args) (args : i.Stub k a)
    (placement : image.fits i.config = true) :
    i.bootToCall (GF := GF) k a image :=
  i.consoleWitness k a args image linked_console.onBoard placement

theorem runtime_console {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) :
    (runtime dt hdt).bootToCall (GF := GF) ⟨0, Nat.zero_lt_succ 0⟩ Reset.reference image := by
  refine boot_on_board _ _ _ ?_ ?_
  · exact ⟨rfl, rfl, by rw [runtime_config]; decide, Reset.fits_program, Reset.fits_handler⟩
  rw [runtime_config]
  exact fits

theorem linked_parser : Runtime.Parser image :=
  ⟨linked_console, sbi_code, after_code, fdt_code, sbi_layout, fdt_layout⟩

/-- The same placement and firmware arguments suffice to return from
the FDT constructor using the ten words in the supplied DTB. -/
theorem tree_on_board [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw)
    (k : Fin i.config.harts) (a : Reset.Args) (args : i.Stub k a)
    (placement : image.fits i.config = true) :
    i.bootToTree (GF := GF) k a image :=
  i.treeWitness k a args image linked_parser.onBoard placement

/-- The supervisor register file can pass pointers outside the range
of the test stub's AUIPC sequence. Only the handler runs here. -/
theorem supervisor_on_board [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw)
    (k : Fin i.config.harts) (placement : image.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) :
    i.supervisorToTree (GF := GF) k image :=
  i.supervisorWitness k image linked_parser.onBoard placement reserved mapped

theorem runtime_tree {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) :
    (runtime dt hdt).bootToTree (GF := GF) ⟨0, Nat.zero_lt_succ 0⟩ Reset.reference image := by
  refine tree_on_board _ _ _ ?_ ?_
  · exact ⟨rfl, rfl, by rw [runtime_config]; decide, Reset.fits_program, Reset.fits_handler⟩
  rw [runtime_config]
  exact fits

theorem request_code : Mapped.codeOK image Processors.Dispatch.rows = true := by decide +kernel
theorem request_layout : image.codeLayout Processors.Dispatch.rows = true := by decide +kernel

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

theorem linked_once : Runtime.OnceCode image := ⟨linked_parser, post_code, post_layout⟩

/-- This ELF publishes the DTB and acquires the EarlyBootInfo initializer
on any board satisfying the same boot and placement contracts. -/
theorem once_on_board [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw)
    (k : Fin i.config.harts) (a : Reset.Args) (args : i.Stub k a)
    (placement : image.fits i.config = true) :
    i.bootToOnce (GF := GF) k a image :=
  i.onceWitness k a args image linked_once.onBoard placement

theorem supervisor_once_on_board [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw)
    (k : Fin i.config.harts) (placement : image.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) :
    i.supervisorToOnce (GF := GF) k image :=
  i.supervisorOnceWitness k image linked_once.onBoard placement reserved mapped

theorem runtime_once {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) :
    (runtime dt hdt).bootToOnce (GF := GF) ⟨0, Nat.zero_lt_succ 0⟩ Reset.reference image := by
  refine once_on_board _ _ _ ?_ ?_
  · exact ⟨rfl, rfl, by rw [runtime_config]; decide, Reset.fits_program, Reset.fits_handler⟩
  rw [runtime_config]
  exact fits

theorem early_layout : image.earlyLayoutOK = true := by decide +kernel

theorem linked_chosen_call : Runtime.ChosenCode image :=
  ⟨linked_once, by decide +kernel, by decide +kernel, early_layout⟩

theorem chosen_call_on_board [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw)
    (k : Fin i.config.harts) (a : Reset.Args) (args : i.Stub k a)
    (placement : image.fits i.config = true) :
    i.bootToChosen (GF := GF) k a image :=
  i.chosenWitness k a args image linked_chosen_call.onBoard placement

theorem supervisor_chosen_call_on_board [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw)
    (k : Fin i.config.harts) (placement : image.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) :
    i.supervisorToChosen (GF := GF) k image :=
  i.supervisorChosenWitness k image linked_chosen_call.onBoard placement reserved mapped

theorem runtime_chosen_call {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) :
    (runtime dt hdt).bootToChosen (GF := GF) ⟨0, Nat.zero_lt_succ 0⟩ Reset.reference image := by
  refine chosen_call_on_board _ _ _ ?_ ?_
  · exact ⟨rfl, rfl, by rw [runtime_config]; decide, Reset.fits_program, Reset.fits_handler⟩
  rw [runtime_config]
  exact fits

theorem linked_find : Runtime.FindCode image :=
  ⟨linked_chosen_call, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem find_on_board [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw)
    (k : Fin i.config.harts) (a : Reset.Args) (args : i.Stub k a)
    (placement : image.fits i.config = true) :
    i.bootToFind (GF := GF) k a image :=
  i.findWitness k a args image linked_find.onBoard placement

theorem supervisor_find_on_board [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw)
    (k : Fin i.config.harts) (placement : image.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) :
    i.supervisorToFind (GF := GF) k image :=
  i.supervisorFindWitness k image linked_find.onBoard placement reserved mapped

theorem runtime_find {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) :
    (runtime dt hdt).bootToFind (GF := GF) ⟨0, Nat.zero_lt_succ 0⟩ Reset.reference image := by
  refine find_on_board _ _ _ ?_ ?_
  · exact ⟨rfl, rfl, by rw [runtime_config]; decide, Reset.fits_program, Reset.fits_handler⟩
  rw [runtime_config]
  exact fits

set_option maxHeartbeats 40000000 in
theorem linked_runtime : Runtime.Linked image :=
  Runtime.Linked.ofChecks linked_find (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem isa_tables : Runtime.Reloc.Isa.roOK (Early.roBytes image) = true := by decide +kernel

open Runtime.Node.Descendant Runtime.Node.Property in
theorem child_bytes : deviceTree.all (supportedChild image) = true := by decide +kernel

open Runtime.Node.Descendant Runtime.Node.Property in
theorem runtime_child {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) :
    ∃ pos key blocks, Group dt 8 pos ∧ childName dt pos = some key ∧
      (runtime dt hdt).bootTo ⟨0,Nat.zero_lt_succ 0⟩ Reset.reference image
        ((runtime dt hdt).segmentPoint (GF := GF) ⟨0,Nat.zero_lt_succ 0⟩ image returnedPC blocks) := by
  refine bootChildName _ _ _ ?_ linked_runtime ?_ ?_ ?_
  · exact ⟨rfl,rfl,by rw [runtime_config]; decide,Reset.fits_program,Reset.fits_handler⟩
  · rw [runtime_config]; exact fits
  · rw [runtime_config]; decide +kernel
  have h := child_bytes
  rw [hdt] at h
  exact h

/-- The wide ASCII load uses a mask from this ELF's read-only segment. -/
theorem ascii_mask : Early.read (Early.roBytes image) 0x190 8 = Runtime.Ascii.mask := by
  decide +kernel

theorem copies_on_board [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw)
    (k : Fin i.config.harts) (a : Reset.Args) (args : i.Stub k a)
    (placement : image.fits i.config = true) (space : Runtime.Geometry.Suitable i.config)
    {n : Nat} (early : Runtime.Metadata.AtCall i.config (i.commonStart image) n) :
    i.bootTo k a image (i.formatPoint (GF := GF) k image (n + Runtime.Metadata.suffixBlocks i.config)) ∧
      (∃ count, i.Result k image (n + Runtime.Metadata.suffixBlocks i.config) count) ∧
      i.CopiesFrom k image n :=
  i.bootFromCall k a args linked_runtime.onBoard placement space early

/-- Check any enabled hart on a compatible board against this ELF. The
concrete search is intentionally a separate, executable premise. -/
theorem format_on_board [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw)
    (k : Fin i.config.harts) (a : Reset.Args) (args : i.Stub k a)
    (placement : image.fits i.config = true) {budget blocks distinct : Nat}
    (check : i.checkBoot k image budget = some (blocks, distinct)) :
    i.bootTo k a image (i.formatPoint (GF := GF) k image blocks) ∧ i.Result k image blocks distinct :=
  i.bootFormat k a args linked_runtime.onBoard placement check

theorem supervisor_format_on_board [platform : Board] [Reset.StubWindow]
    {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} {pa : PAddr} {fw : Nat} (i : Runtime.Input machine dt pa fw)
    (k : Fin i.config.harts) (placement : image.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) {budget blocks distinct : Nat}
    (check : i.checkBoot k image budget = some (blocks, distinct)) :
    i.supervisorTo k image (i.formatPoint (GF := GF) k image blocks) ∧ i.Result k image blocks distinct :=
  i.supervisorFormat k linked_runtime.onBoard placement reserved mapped check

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

theorem deep_stack : image.dataLayout Regions.deep 0xc000 true = true := by decide +kernel
theorem search_code : Mapped.codeOK image Reset.searchRows = true := by decide +kernel
theorem search_layout : image.codeLayout Reset.searchRows = true := by decide +kernel

def searchInput (dt : File) : Bool :=
  Regions.Search.inputOK (Early.roBytes image) (fun i => Dtb.byte dt (40 + i))

theorem search_checks : deviceTree.all searchInput = true := by decide +kernel

theorem searchEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.SearchInput image (Dtb.byte dt) := by
  have hi := chosen_checks
  have hx := args_checks
  have hy := search_checks
  rw [hdt, Option.all_some] at hx hy
  rw [hdt, Option.all_some, chosenInput, Bool.and_eq_true] at hi
  exact ⟨⟨⟨hi.1, hi.2, chosen_code, chosen_layout, early_layout⟩, hx, extra_code, extra_layout⟩,
    deep_stack, hy, search_code, search_layout⟩

/-- The same boot witness now reaches the iterator over the memory
node's reg property. Its result buffer and saved registers remain owned. -/
theorem iris_iterator {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.iteratorPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_iterator image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (searchEvidence dt hdt) g

/-- Export layout, symbol binding and operational evidence for a single
loaded ELF. The optional DTB must also be the one checked above. -/
theorem checked_iterator {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    elf.load = some image ∧ image.checkSymbols KA.bindings = true ∧
    KA.linked.Valid ∧ KA.linked.matchesImage image = true ∧
    Reset.iteratorPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m :=
  ⟨loaded, symbols, KA.valid, kernel_layout, iris_iterator dt hdt g⟩

theorem dram_code : Mapped.codeOK image Regions.Dram.rows = true := by decide +kernel
theorem dram_layout : image.codeLayout Regions.Dram.rows = true := by decide +kernel

theorem dram_input : deviceTree.all (fun dt =>
    Regions.Dram.inputOK (fun i => Dtb.byte dt (40 + i))) = true := by decide +kernel

theorem dramEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.DramInput image (Dtb.byte dt) := by
  have hi := dram_input
  rw [hdt, Option.all_some] at hi
  exact ⟨searchEvidence dt hdt, post_code, hi, dram_code, dram_layout⟩

theorem iris_dram {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.dramPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_dram image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (dramEvidence dt hdt) g

theorem reserved_code : Mapped.codeOK image Regions.Reserved.extraRows = true := by decide +kernel
theorem reserved_layout : image.codeLayout Regions.Reserved.extraRows = true := by decide +kernel

theorem reserved_input : deviceTree.all (fun dt =>
    Regions.Reserved.inputOK (Early.roBytes image) (fun i => Dtb.byte dt (40 + i))) = true := by decide +kernel

theorem reservedEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.ReservedInput image (Dtb.byte dt) := by
  have hi := reserved_input
  rw [hdt, Option.all_some] at hi
  exact ⟨dramEvidence dt hdt, hi, reserved_code, reserved_layout⟩

theorem iris_reserved {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.reservedPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_reserved image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (reservedEvidence dt hdt) g

theorem collect_code : Mapped.codeOK image Regions.Collect.extraRows = true := by decide +kernel
theorem collect_layout : image.codeLayout Regions.Collect.extraRows = true := by decide +kernel

theorem collect_input : deviceTree.all (fun dt =>
    Regions.Collect.inputOK (Early.roBytes image) (fun i => Dtb.byte dt (40 + i))) = true := by decide +kernel

theorem collectEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.CollectInput image (Dtb.byte dt) := by
  have hi := collect_input
  rw [hdt, Option.all_some] at hi
  exact ⟨reservedEvidence dt hdt, hi, collect_code, collect_layout⟩

theorem iris_collect {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.collectPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_collect image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (collectEvidence dt hdt) g

theorem normalized_code : Mapped.codeOK image Regions.Normalize.extraRows = true := by decide +kernel
theorem normalized_layout : image.codeLayout Regions.Normalize.extraRows = true := by decide +kernel

theorem normalizedEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.NormalizedInput image (Dtb.byte dt) :=
  ⟨collectEvidence dt hdt, normalized_code, normalized_layout⟩

theorem iris_normalized {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.normalizedPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_normalized image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (normalizedEvidence dt hdt) g

theorem published_code : Mapped.codeOK image Publish.extraRows = true := by decide +kernel
theorem published_layout : image.codeLayout Publish.extraRows = true := by decide +kernel

theorem publishedEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.PublishedInput image (Dtb.byte dt) :=
  ⟨normalizedEvidence dt hdt, published_code, published_layout⟩

theorem iris_published {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.publishedPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_published image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (publishedEvidence dt hdt) g

theorem init_symbols : image.checkSymbols KA.initBindings = true := by decide +kernel

theorem kernel_inputs : deviceTree.all (fun dt =>
    KernelInit.Cpus.inputOK (Early.roBytes image) (fun i => Dtb.byte dt (40 + i)) &&
    KernelInit.Isa.inputOK (Early.roBytes image) (fun i => Dtb.byte dt (40 + i))) = true := by
  decide +kernel

theorem kernelInputs (dt : File) (hdt : deviceTree = some dt) :
    KernelInit.Cpus.inputOK (Early.roBytes image) (fun i => Dtb.byte dt (40 + i)) = true ∧
    KernelInit.Isa.inputOK (Early.roBytes image) (fun i => Dtb.byte dt (40 + i)) = true := by
  have h := kernel_inputs
  rw [hdt, Option.all_some, Bool.and_eq_true] at h
  exact h

theorem isa_code : Mapped.codeOK image KernelInit.extraRows = true := by decide +kernel
theorem isa_layout : image.codeLayout KernelInit.extraRows = true := by decide +kernel

theorem isaEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.IsaInput image (Dtb.byte dt) :=
  ⟨publishedEvidence dt hdt, (kernelInputs dt hdt).1, (kernelInputs dt hdt).2, isa_code, isa_layout⟩

theorem iris_isa {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.isaPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_isa image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (isaEvidence dt hdt) g

theorem extensions_code : Mapped.codeOK image Extensions.extraRows = true := by decide +kernel
theorem extensions_layout : image.codeLayout Extensions.extraRows = true := by decide +kernel

theorem extensionsEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.ExtensionsInput image (Dtb.byte dt) :=
  ⟨isaEvidence dt hdt, extensions_code, extensions_layout⟩

theorem iris_extensions {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.extensionsPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_extensions image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (extensionsEvidence dt hdt) g

theorem allocator_code : Mapped.codeOK image Allocator.extraRows = true := by decide +kernel
theorem allocator_layout : image.codeLayout Allocator.extraRows = true := by decide +kernel

theorem allocatorEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.AllocatorInput image (Dtb.byte dt) :=
  ⟨extensionsEvidence dt hdt, allocator_code, allocator_layout⟩

theorem iris_allocator {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.allocatorPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_allocator image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (allocatorEvidence dt hdt) g

theorem logger_writable : image.dataLayout Logger.objectPA 16 true = true := by decide +kernel
theorem logger_table : Logger.table.matchesBytes (Early.roBytes image) = true := by decide +kernel

theorem logger_code : Mapped.codeOK image Logger.extraRows = true := by decide +kernel
theorem logger_layout : image.codeLayout Logger.extraRows = true := by decide +kernel

theorem loggerEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.LoggerInput image (Dtb.byte dt) :=
  ⟨allocatorEvidence dt hdt, logger_writable, logger_table, logger_code, logger_layout⟩

theorem iris_logger {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.loggerPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_logger image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (loggerEvidence dt hdt) g

theorem processor_samples : deviceTree.all (fun dt =>
    KernelInit.Processors.inputOK (Early.roBytes image) (fun i => Dtb.byte dt (40 + i))) = true := by
  decide +kernel

theorem processorsInput (dt : File) (hdt : deviceTree = some dt) :
    KernelInit.Processors.inputOK (Early.roBytes image) (fun i => Dtb.byte dt (40 + i)) = true := by
  have h := processor_samples
  rw [hdt, Option.all_some] at h
  exact h

theorem processors_code : Mapped.codeOK image Processors.extraRows = true := by decide +kernel
theorem processors_layout : image.codeLayout Processors.extraRows = true := by decide +kernel

theorem processorsEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.ProcessorsInput image (Dtb.byte dt) :=
  ⟨loggerEvidence dt hdt, processorsInput dt hdt, processors_code, processors_layout⟩

theorem iris_processors {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.processorsPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_processors image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (processorsEvidence dt hdt) g

theorem ids_code : Mapped.codeOK image CpuLocal.publishRows = true := by decide +kernel
theorem ids_layout : image.codeLayout CpuLocal.publishRows = true := by decide +kernel
theorem ids_data : image.dataLayout CpuLocal.idPA 4 true = true ∧
    image.dataLayout CpuLocal.countPA 4 true = true := by decide +kernel

theorem cpuLocal_code : Mapped.codeOK image CpuLocal.extraRows = true := by decide +kernel
theorem cpuLocal_layout : image.codeLayout CpuLocal.extraRows = true := by decide +kernel

theorem cpuLocalEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.CpuLocalInput image (Dtb.byte dt) :=
  ⟨processorsEvidence dt hdt, cpuLocal_code, cpuLocal_layout⟩

theorem iris_cpuLocal {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.cpuLocalPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_cpuLocal image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (cpuLocalEvidence dt hdt) g

theorem idsEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.IdInput image (Dtb.byte dt) :=
  ⟨cpuLocalEvidence dt hdt, ids_data.1, ids_data.2, ids_code, ids_layout⟩

theorem iris_meta {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.metaPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_meta image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (idsEvidence dt hdt) g

theorem format_code : Mapped.codeOK image FrameMeta.extraRows = true := by decide +kernel
theorem format_layout : image.codeLayout FrameMeta.extraRows = true := by decide +kernel

theorem formatEvidence (dt : File) (hdt : deviceTree = some dt) :
    Reset.FormatInput image (Dtb.byte dt) :=
  ⟨idsEvidence dt hdt, format_code, format_layout⟩

theorem iris_format {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.formatPrefix (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m := by
  have hh := header_checks
  rw [hdt, Option.all_some] at hh
  exact Reset.witness_format image checkedCode checkedLayout post_code post_layout
    (Dtb.byte dt) (Dtb.readable hh).1 (formatEvidence dt hdt) g

theorem iris_meta_pages {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (dt : File) (hdt : deviceTree = some dt) (g : GState) :
    Reset.withMetaPages (GF := GF) image (Dtb.byte dt)
      (bootWitness (Reset.boot image (Dtb.byte dt)) g).m :=
  (iris_format dt hdt g).pages

run_cmd do
  for name in [``MachCSL.bootRun_succeeds, ``MachCSL.bootShape_bootWitness, ``MachineConfig.Valid.boot,
               ``default_pma, ``boot_check_pma, ``bootFacts.pma_match,
               ``MachineConfig.SailCompatible.matching, ``Runtime.Input.boot, ``Runtime.Input.injective,
               ``Runtime.Input.expand, ``Runtime.Input.Stub.expand,
               ``Runtime.Input.powerOn, ``Runtime.Input.loaded, ``Runtime.Input.count, ``Runtime.Input.table, ``Runtime.template, ``Runtime.room.copies,
               ``Runtime.room.descriptors, ``runtime_config, ``request_code, ``request_layout,
               ``bootLand_firmware, ``Reset.witnessAt, ``Reset.handoffAt, ``Runtime.Input.rustArgs,
               ``Runtime.Input.assembly, ``Runtime.Input.fromReset, ``Runtime.Input.witness,
               ``Runtime.Assembly.onBoard, ``Runtime.Console.onBoard, ``Runtime.Input.fromResetToCall,
               ``Runtime.Input.rustToCall, ``Runtime.Input.fromHandoffToCall,
               ``Runtime.Input.consoleWitness, ``linked_console, ``boot_on_board, ``runtime_console,
               ``Runtime.Parser.onBoard, ``Runtime.headerWord, ``Runtime.Input.header,
               ``Runtime.Input.hartId_bound, ``Runtime.Input.storedId, ``Runtime.Input.Stub.reachable,
               ``Runtime.Input.headerBytes, ``Runtime.Input.headerFree, ``Runtime.Input.callToTree,
               ``Runtime.Input.Stub.mapped, ``Runtime.Input.translateByte, ``Runtime.Input.recoverDtb,
               ``Runtime.Input.fromHandoffToTree, ``Runtime.Input.fromResetToTree,
               ``Runtime.Input.treeWitness, ``Runtime.Input.supervisorWitness, ``supervisor_on_board,
               ``linked_parser, ``tree_on_board, ``runtime_tree,
               ``Mapped.certifyIn, ``Early.run_pathIn, ``Rust.PostFdt.postPath,
               ``Runtime.OnceCode.onBoard, ``Runtime.Input.onceFree, ``Runtime.Input.recordWords,
               ``Runtime.Input.recordStart, ``Runtime.Input.treeToOnce, ``Runtime.Input.fromResetToOnce,
               ``Runtime.Input.onceWitness, ``Runtime.Input.supervisorOnceWitness, ``linked_once,
               ``once_on_board, ``supervisor_once_on_board, ``runtime_once,
               ``Runtime.Chosen.count, ``Runtime.Chosen.invoke, ``Runtime.ChosenCode.onBoard,
               ``Runtime.Input.reserveCall, ``Runtime.Input.readyToSearch, ``Runtime.Input.onceToChosen,
               ``Runtime.Input.chosenWitness, ``Runtime.Input.supervisorChosenWitness,
               ``linked_chosen_call, ``chosen_call_on_board, ``supervisor_chosen_call_on_board,
               ``runtime_chosen_call,
               ``Runtime.Input.extendSupervisor, ``Runtime.Input.extendReset,
               ``Runtime.Input.structureBounds, ``Runtime.Find.start_eq, ``Runtime.Find.length_eq,
               ``Runtime.Find.within, ``Runtime.Find.run, ``Runtime.Find.count, ``Runtime.Find.keyRange,
               ``Runtime.Find.args, ``Runtime.FindCode.onBoard, ``Runtime.Input.chosenToFind,
               ``Runtime.Input.findWitness, ``Runtime.Input.supervisorFindWitness,
               ``Runtime.bootArguments, ``Runtime.bootGprs, ``Runtime.Input.replayStart_eq,
               ``Runtime.Replay.Program.sound, ``Runtime.Replay.Program.executeCached_eq,
               ``Runtime.Coverage.search_sound, ``Runtime.Coverage.checked, ``Runtime.Coverage.linkedRows,
               ``Runtime.Input.tailMemory, ``Runtime.Input.tailReserve, ``Runtime.Input.tailFits,
               ``Runtime.ProgramLayout.available, ``Runtime.Linked.onBoard, ``Runtime.Input.runTo,
               ``Runtime.reportFor_sound, ``Runtime.Report.Word.borrow, ``Runtime.Report.cpuCount,
               ``Runtime.Report.partition, ``Runtime.Report.descriptorSpace, ``Runtime.Report.apSlot,
               ``Runtime.Report.pools, ``Runtime.room_iff_maxBankSize, ``Runtime.Input.noReportAboveLimit,
               ``Runtime.Input.checkBoot_onBoard, ``Runtime.Input.checkBoot_sound, ``Runtime.Input.bootFormat, ``Runtime.Input.supervisorFormat,
               ``Runtime.Coverage.search_complete, ``Runtime.Coverage.search_stable,
               ``Runtime.Input.checkBoot_of_run, ``Runtime.Input.checkBoot_exact,
               ``Runtime.Input.bootSegment, ``Runtime.Input.supervisorSegment,
               ``Runtime.Input.checkDevice_eq, ``Runtime.Input.checkStub_eq,
               ``Runtime.Simulation.track, ``Runtime.Simulation.report, ``Runtime.Simulation.hart_word,
               ``Runtime.View.run, ``Runtime.View.sites_bank, ``Runtime.Replay.Program.of_sites,
               ``Runtime.Input.uniform_onBoard, ``Runtime.Input.uniform_exact, ``Runtime.Input.template_exact,
               ``Runtime.Input.requiredSpace, ``Runtime.Input.noReport, ``Runtime.Input.reportFields,
               ``Runtime.Input.separatedStart, ``Runtime.Input.takeDescriptors,
               ``Runtime.Input.highValid, ``Runtime.Input.takeHigh,
               ``Runtime.Coverage.distinctCount, ``Runtime.Allocation.allocateAtFrame,
               ``Runtime.Allocation.allocatePages, ``Runtime.Allocation.Batch.verify,
               ``Runtime.Allocation.Batch.Calls.spill, ``Runtime.Allocation.Batch.Calls.preserve,
               ``Runtime.Input.descriptorStep, ``Runtime.Input.takeBootSequence,
               ``Runtime.Input.issueSequenceAt, ``Runtime.Input.takeRemainingHigh,
               ``Runtime.Pools.Cursors.Valid.highPages, ``Runtime.Pools.AP.success_iff,
               ``Runtime.Pools.AP.reserve, ``Runtime.Pools.AP.allocateBoot, ``Runtime.Pools.AP.linkedBoot,
               ``Runtime.Metadata.Descriptor.resumeOfReport, ``Runtime.Input.descriptorCall,
               ``Runtime.Input.descriptorPath, ``Runtime.Input.descriptorSequence,
               ``Runtime.Input.descriptorInitRun, ``Runtime.Input.descriptorInitPath,
               ``Runtime.Input.descriptorAccess, ``Runtime.Input.descriptorWord, ``Runtime.Input.descriptorNext,
               ``Runtime.Geometry.Suitable.mergeOK, ``Runtime.Geometry.Suitable.selectOK,
               ``Runtime.Geometry.Selection.highBranch, ``Runtime.Geometry.Selection.scanRun,
               ``Runtime.Geometry.selectSites, ``Runtime.Geometry.Prefer.largest,
               ``Runtime.Geometry.Suitable.scanOK, ``Runtime.Geometry.Normalize.execute,
               ``Runtime.Geometry.Selection.logger, ``Runtime.Allocation.Processors.fromSelection,
               ``Runtime.Allocation.Processors.fromCount, ``Runtime.Allocation.fromCaller,
               ``Runtime.Metadata.finish, ``Runtime.Metadata.complete, ``Runtime.Input.familyCall,
               ``Runtime.Input.survey_call, ``Runtime.Input.survey_format, ``Runtime.Input.fromCall,
               ``Runtime.Input.bootFromCall, ``Runtime.Input.supervisorFromCall,
               ``Runtime.Geometry.DecodeRoute.field, ``Runtime.Geometry.DecodeRoute.run,
               ``Runtime.Geometry.Parser.start, ``Runtime.Geometry.Parser.memory,
               ``Runtime.Geometry.Parser.kernel, ``Runtime.Geometry.Parser.publish,
               ``Runtime.Node.Property.bootValidated, ``Runtime.Node.Descendant.bootScan,
               ``Runtime.Node.Descendant.bootChildName, ``Runtime.Node.PublishedFrom.globals,
               ``Runtime.Iterator.endRun, ``Runtime.Iterator.endCount,
               ``Runtime.Allocation.Processors.Lookup.runAt, ``Runtime.Allocation.Processors.NodeInfo.first,
               ``Runtime.Allocation.Processors.NodeInfo.more, ``Runtime.Allocation.Processors.FailInfo.first,
               ``Runtime.Allocation.Processors.FailInfo.more, ``Runtime.Allocation.Processors.CpuMap.child,
               ``Runtime.Reloc.run_eq, ``Runtime.Reloc.Match.peek,
               ``Runtime.Reloc.Isa.certificate, ``Runtime.Reloc.Isa.processor,
               ``Runtime.Reloc.Files.info, ``Runtime.Reloc.Files.failInfo,
               ``Runtime.Reloc.Files.enterCpus, ``Runtime.Reloc.Child.runChild,
               ``Runtime.Reloc.Child.runItem, ``Runtime.Reloc.Child.enumerate,
               ``Runtime.Reloc.Child.Route.run, ``Runtime.Reloc.Snapshot.recover_ok,
               ``Runtime.Reloc.Snapshot.search_sound, ``Runtime.Input.callFromCpus,
               ``Runtime.Input.bootFromCpus, ``isa_tables,
               ``child_bytes, ``runtime_child,
               ``Runtime.Reloc.Cut.thaw, ``Runtime.Reloc.Cut.correct,
               ``Runtime.Reloc.Cut.combine, ``Runtime.Reloc.Args.source,
               ``Runtime.Reloc.Args.execute, ``Runtime.Input.memoryIterator,
               ``Runtime.Input.bootMemoryIterator, ``Runtime.Input.supervisorMemoryIterator,
               ``Runtime.Reloc.Snapshot.fromSearch, ``Runtime.Reloc.Snapshot.splitAt,
               ``Runtime.Input.atMemory, ``Runtime.Input.middleOfSearch,
               ``Runtime.Input.middleOfPrefix, ``Runtime.Input.callFromMiddle,
               ``Runtime.Input.bootFromMiddle, ``Runtime.Input.supervisorFromMiddle,
               ``Runtime.Reloc.Discover.initial, ``Runtime.Reloc.Discover.entered,
               ``Runtime.Reloc.Discover.source, ``Runtime.Reloc.Discover.context,
               ``Runtime.Input.ramFromMemory, ``Runtime.Input.atReservations,
               ``Runtime.Input.afterRamOfSearch, ``Runtime.Input.afterRamOfPrefix,
               ``Runtime.Input.middleOfRAM, ``Runtime.Input.bootReservations,
               ``Runtime.Input.supervisorReservations, ``Runtime.Input.bootFromRAM,
               ``Runtime.Input.supervisorFromRAM,
               ``Runtime.Reloc.Reserve.mask, ``Runtime.Reloc.Reserve.beginMap,
               ``Runtime.Reloc.Reserve.prepare, ``Runtime.Reloc.Reserve.kernel,
               ``Runtime.Reloc.Reserve.publish, ``Runtime.Reloc.Reserve.execute,
               ``Runtime.Input.extension, ``Runtime.Input.regionResult,
               ``Runtime.Input.afterRegionsOfSearch, ``Runtime.Input.afterRegionsOfPrefix,
               ``Runtime.Input.callFromRegions, ``Runtime.Input.bootRegions,
               ``Runtime.Input.supervisorRegions, ``Runtime.Input.bootFromRegions,
               ``Runtime.Input.supervisorFromRegions,
               ``Runtime.Reloc.Select.rebuild, ``Runtime.Reloc.Select.found,
               ``Runtime.Reloc.Select.cpus, ``Runtime.Input.probeOfSearch,
               ``Runtime.Input.probeOfPrefix, ``Runtime.Input.afterRegionsOfProbe,
               ``Runtime.Input.reachFromAllocator, ``Runtime.Reloc.Select.canonical,
               ``Runtime.Reloc.Value.sltu_eq, ``Runtime.Input.extensionGlobals,
               ``Runtime.Reloc.IsaBegin.run, ``Runtime.Reloc.Feature.execute,
               ``Runtime.Reloc.Feature.source, ``Runtime.Reloc.Feature.reached,
               ``Runtime.Reloc.Feature.ready, ``Runtime.Reloc.IsaExit.run,
               ``Runtime.Reloc.IsaExit.Done.bits, ``Runtime.Reloc.hartCount_eq,
               ``Runtime.Input.certifiedProbe, ``Runtime.Input.certifiedCall,
               ``Runtime.Input.bootCertified, ``Runtime.Input.supervisorCertified,
               ``Runtime.Input.uniformOfCall, ``Runtime.Input.certifiedBudget,
               ``Runtime.deviceFits_iff, ``Runtime.stubFits_iff, ``Runtime.Input.mappedOfSuitable,
               ``Runtime.checkDeviceCertified, ``Runtime.checkStubCertified,
               ``Runtime.fromCertifiedDevice, ``Runtime.fromCertifiedStub,
               ``Runtime.DtbPlacement.selection_iff, ``Runtime.DtbPlacement.metadata_iff,
               ``Runtime.DtbPlacement.suitable_iff, ``Runtime.DtbPlacement.contains_iff,
               ``Runtime.DtbPlacement.relocated, ``Runtime.DtbPlacement.deviceFits_at,
               ``Runtime.DtbPlacement.supervisorAt, ``Runtime.DtbPlacement.bootAt,
               ``Runtime.Node.Property.bootName, ``Runtime.Ascii.run, ``Runtime.Ascii.textFile,
               ``Runtime.Ascii.maskRead, ``ascii_mask, ``copies_on_board,
               ``Runtime.fromDevice, ``Runtime.fromStub,
               ``linked_runtime, ``format_on_board, ``supervisor_format_on_board,
               ``linked_find, ``find_on_board, ``supervisor_find_on_board, ``runtime_find,
               ``Processors.Request.slots, ``Processors.Request.bounds, ``Processors.Request.post,
               ``Processors.Dispatch.single, ``Processors.Dispatch.multi, ``Allocator.SelectOK.allocate,
               ``FrameMeta.ScanOK.toFormat, ``FrameMeta.trackedBounds, ``bootConfig_supported, ``loadable, ``loaded, ``relimit, ``symbols, ``KA.valid, ``KernelLayout.Valid.bss_separate,
               ``kernel_layout, ``bss_zero, ``Bss.Placement.allBytes, ``Copy.memcpy_at, ``live_prefix, ``fits, ``entry, ``word, ``initial_read, ``iris_entry,
               ``first_step, ``checks, ``store, ``mappings, ``paged, ``high_word, ``jump,
               ``high_page_intro, ``iris_high, ``handoff, ``prefix_code, ``switch_code,
               ``identity_word, ``separated, ``layout, ``initial_windows, ``exit_agrees, ``iris_boot,
               ``bss_code, ``bss_layout, ``linear_word, ``rust_code, ``console_code,
               ``toConsole_count, ``Bss.allBytes, ``first_args, ``iris_first_call,
               ``service_handoff, ``checkedCode, ``checkedLayout, ``fdt_count, ``Sbi.text,
               ``Sbi.fallback_service, ``iris_fdt, ``header_checks, ``dram_config, ``iris_qemu_header,
               ``copy_code, ``Copy.linked, ``Copy.memcpy, ``Copy.info, ``post_code, ``post_layout,
               ``early_layout, ``chosen_code, ``publish_code, ``chosen_layout,
               ``publish_layout, ``chosen_checks, ``Early.chosenFromCaller, ``Early.chosenCounts,
               ``Early.chosenVisited, ``chosen_count, ``Reset.post_count, ``iris_reset, ``iris_post,
               ``iris_chosen, ``Publish.publish, ``Publish.count, ``extra_code, ``extra_layout,
               ``args_checks, ``Args.counts, ``Args.extra_visited, ``Args.path, ``Regions.call,
               ``region_count, ``iris_regions, ``deep_stack, ``search_code, ``search_layout, ``search_checks,
               ``Regions.enter, ``Regions.Fill.loop, ``Regions.buffers, ``Regions.initPath, ``init_count,
               ``Regions.Search.counts, ``Regions.Search.extra_visited, ``Regions.Search.searchPath,
               ``Image.extendCode, ``iterator_count, ``iris_iterator, ``checked_iterator,
               ``dram_code, ``dram_layout, ``dram_input, ``Regions.Dram.masked, ``Regions.Dram.parse,
               ``Regions.Dram.counts, ``Regions.Dram.visited, ``dram_count, ``Reset.stage.next, ``iris_dram,
               ``reserved_code, ``reserved_layout, ``reserved_input, ``reserved_count, ``iris_reserved,
               ``collect_code, ``collect_layout, ``collect_input, ``collect_count, ``iris_collect,
               ``Regions.Reserved.counts, ``Regions.Reserved.visited, ``Regions.Collect.counts, ``Regions.Collect.visited,
               ``Regions.Normalize.Align.counts, ``Regions.Normalize.Merge.counts, ``Regions.Normalize.Merge.self_copy,
               ``Regions.Normalize.Restore.count, ``Regions.Normalize.alignVisited, ``Regions.Normalize.mergeVisited,
               ``Regions.Normalize.Merge.MergeOK.execute, ``Regions.Normalize.partition, ``Regions.Normalize.disjoint, ``Regions.Normalize.excludes_reserved,
               ``normalized_code, ``normalized_layout, ``normalized_count, ``iris_normalized,
               ``published_code, ``published_layout, ``published_count, ``iris_published,
               ``init_symbols, ``Mapped.Call.invoke, ``Mapped.Prologue.enter, ``KernelInit.enterAt, ``KernelInit.placed,
               ``KernelInit.Cpus.counts, ``KernelInit.Isa.count, ``KernelInit.counts, ``KernelInit.cpus_visited, ``KernelInit.isa_visited,
               ``KernelInit.execute, ``isa_code, ``isa_layout, ``kernel_inputs, ``isa_count, ``iris_isa,
               ``KernelInit.Isa.words, ``KernelInit.Isa.initializeOnce, ``extensions_code, ``extensions_layout, ``extensions_count, ``iris_extensions,
               ``Allocator.SelectOK.scan, ``Allocator.counts, ``Allocator.visited, ``Allocator.fields, ``Allocator.usable, ``Allocator.largest,
               ``allocator_code, ``allocator_layout, ``allocator_count, ``iris_allocator,
               ``Logger.callback, ``Logger.acquire, ``Logger.count, ``Reset.object_free, ``logger_writable, ``logger_table,
               ``logger_code, ``logger_layout, ``logger_count, ``iris_logger,
               ``Mapped.AddressPair.materialize, ``Bss.linked, ``Bss.Links.toRust, ``KernelInit.Processors.count,
               ``Processors.copy_same, ``Processors.counts, ``Processors.visited, ``Processors.counted, ``Processors.Bsp.single_hart, ``Processors.Bsp.count,
               ``processor_samples, ``processors_code, ``processors_layout, ``processors_count, ``iris_processors,
               ``CpuLocal.disabled, ``CpuLocal.interrupt, ``CpuLocal.placed, ``CpuLocal.locate, ``CpuLocal.target, ``cpuLocal_code, ``cpuLocal_layout, ``cpuLocal_count, ``iris_cpuLocal,
               ``CpuLocal.publish, ``CpuLocal.publish_count, ``Reset.toMeta, ``ids_code, ``ids_layout, ``ids_data, ``idsEvidence,
               ``Early.run_preserves, ``Early.observe_path_live, ``Early.observe_boot, ``Early.replay_preserves, ``KernelInit.observe_live,
               ``CpuLocal.established, ``CpuLocal.parser_preserves, ``CpuLocal.chosen_keeps,
               ``CpuLocal.args_keeps, ``CpuLocal.setup_keeps, ``CpuLocal.buffers_preserve,
               ``CpuLocal.epilogues_preserve, ``Reset.witness_meta, ``meta_count,
               ``iris_meta, ``FrameMeta.counts, ``FrameMeta.visited, ``FrameMeta.linkedScan, ``FrameMeta.ScanOK.execute,
               ``FrameMeta.bounds, ``FrameMeta.interrupt, ``FrameMeta.takeLock, ``FrameMeta.execute,
               ``format_count, ``format_code, ``format_layout, ``formatEvidence, ``iris_format,
               ``Allocator.Cursor.Fits.noWrap, ``Allocator.Cursor.Valid.advance, ``Allocator.Cursor.excluded,
               ``Allocator.Cursor.Valid.take, ``Allocator.initial_free, ``Allocator.decoded_free,
               ``FrameMeta.countBounds, ``FrameMeta.pageCount_spec, ``FrameMeta.sizingFor, ``FrameMeta.fitsFor, ``FrameMeta.sizing, ``FrameMeta.fits, ``FrameMeta.residual, ``iris_meta_pages] do
    let deps ← Lean.collectAxioms name
    if deps.contains ``sorryAx then
      throwError "{name} depends on sorryAx"
    for dep in deps do
      if dep.toString.startsWith "M0." then
        throwError "{name} depends on a client axiom {dep}"
    let external := deps.filter fun n => n.toString.startsWith "LeanRV64D.riscv_"
    logInfo m!"{name} checked ({deps.size} axioms, {external.size} Sail externs)"

end M0.Artifact
