import M0
import MachCSL.Binary.Embed

/-! Optional regression on four QEMU device trees, one synthetic variant and one ELF.
See docs/m0.md for the dump commands. The tests check the reset PMA and
the path to fmt::write. The five long searches use native reduction.
The byte/layout checks and the general proof remain kernel checked. -/
namespace M0.ConfigChecks
open MachCSL M0.Regions.Normalize

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def elf : File := binary_file% ".lake/m0/m0.elf"
def image := elf.load.get (by decide +kernel)

def dt1 : File := binary_file% ".lake/m0/virt.dtb"
def dt2 : File := binary_file% ".lake/m0/virt-2-64.dtb"
def dt4 : File := binary_file% ".lake/m0/virt-4-128.dtb"
def dt8 : File := binary_file% ".lake/m0/virt-8-256.dtb"

def board (n mib : Nat) : MachineConfig := ⟨n,⟨0x80000000,mib * 1024 * 1024⟩⟩
def resources (n mib : Nat) : Runtime.Resources := ⟨(board n mib).ram,List.range n⟩

private def input (n mib : Nat) (dt : File) (pa : PAddr)
    (decoded : Runtime.discover dt = some (resources n mib))
    (placement : pa.toNat < (board n mib).ram.limit)
    (valid : ((resources n mib).config dt pa 0x200000).Valid) :
    Runtime.Input (board n mib) dt pa 0x200000 where
  resources := resources n mib
  decoded := decoded
  placement := placement
  distinct := List.nodup_range
  present := fun _ h => List.mem_range.mp h
  supported := ⟨valid, by simp [Runtime.Resources.config,resources,board],⟨Nat.le_refl _,Nat.le_refl _⟩⟩

def one := input 1 128 dt1 0x87e00000 (by decide +kernel) (by decide) (by constructor <;> decide +kernel)
def two := input 2 64 dt2 0x83e00000 (by decide +kernel) (by decide) (by constructor <;> decide +kernel)
def four := input 4 128 dt4 0x87e00000 (by decide +kernel) (by decide) (by constructor <;> decide +kernel)
def eight := input 8 256 dt8 0x8fe00000 (by decide +kernel) (by decide) (by constructor <;> decide +kernel)

theorem supported1 : (board 1 128).SailCompatible :=
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩

theorem supported2 : (board 2 64).SailCompatible :=
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩

theorem supported4 : (board 4 128).SailCompatible :=
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩

theorem supported8 : (board 8 256).SailCompatible :=
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩

theorem dispatch : Mapped.codeOK image Processors.Dispatch.rows = true ∧
    image.codeLayout Processors.Dispatch.rows = true ∧
    image.checkSymbols KA.bindings = true ∧ image.checkSymbols KA.initBindings = true := by
  decide +kernel

structure Checks (b : BootConfig) (pages : Nat) : Prop where
  same : File.loadFor elf b = some image
  placement : image.fits b = true
  layout : (layoutFor b).Valid
  capacity : Runtime.room b
  metadata : FrameMeta.pageCount b.ram = pages
  merge : Merge.MergeOK b
  select : Allocator.SelectOK (layoutFor b)
  scan : FrameMeta.ScanOK b (layoutFor b).regions

local macro "check_config" : tactic =>
  `(tactic| exact ⟨by kernel_rfl,by decide +kernel,by constructor <;> decide +kernel,
    by decide +kernel,by decide +kernel,
    by intro r xs dst; rw [Early.observe, Merge.through]; kernel_rfl,
    by intro r xs vs; kernel_rfl,by intro r xs vs ro dt; kernel_rfl⟩)

theorem small : Checks two.config 256 := by check_config
theorem middle : Checks four.config 512 := by check_config
theorem big : Checks eight.config 1024 := by check_config

/-- Every hart sees the loaded DTB byte with the board's RAM attributes
after executing the real Sail reset sequence. -/
def BootCheck {m : MachineConfig} (ok : m.SailCompatible)
    {dt : File} {pa : PAddr} (i : Runtime.Input m dt pa 0x200000) : Prop :=
  letI : Board := ⟨m,ok⟩
  ∀ (fw : BootImage) (g : GState), ∃ g' : GState, bootShape (i.initial image fw) g g' ∧
    ∀ cpu : Fin i.config.harts, ∀ j, j < dt.size →
      let a := pa + BitVec.ofNat 64 j
      g'.m.mem.read (hartAgent (i.hart cpu)) (g'.m.tv (i.hart cpu)) a =
          some (BitVec.ofNat 8 (dt.byte j)) ∧
        LeanRV64D.Functions.matching_pma_region (g'.m.regs (i.hart cpu) .pma_regions)
          (.Physaddr a) 1 = some ramRegion

theorem boot {m : MachineConfig} (ok : m.SailCompatible)
    {dt : File} {pa : PAddr} (i : Runtime.Input m dt pa 0x200000)
    (fits : image.fits i.config = true) : BootCheck ok i := by
  letI : Board := ⟨m,ok⟩
  intro fw g
  obtain ⟨g',hs,hdt,_⟩ := Runtime.Input.powerOn i image fw fits ok.toValid g
  refine ⟨g',hs,?_⟩
  intro cpu j hj
  exact ⟨(hdt cpu).2 j hj, hs.2.2.1.pma_match (i.hart cpu)
    (ok.bank.subrange i.dtb_ram j 1 hj (by omega)) (by decide) (by decide)⟩

theorem boot1 : BootCheck supported1 one := boot supported1 one (by decide +kernel)
theorem boot2 : BootCheck supported2 two := boot supported2 two small.placement
theorem boot4 : BootCheck supported4 four := boot supported4 four middle.placement
theorem boot8 : BootCheck supported8 eight := boot supported8 eight big.placement

/-- Check the ELF bytes once. Each target board reuses this certificate. -/
theorem linked : Runtime.FindCode image := by
  iterate 6 constructor
  all_goals decide +kernel

set_option maxHeartbeats 40000000 in
theorem fullCode : Runtime.Linked image :=
  Runtime.Linked.ofChecks linked (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Exercise nonzero boot IDs as well as three different DTB pointers.
These instructions belong to the test firmware, outside the ELF. -/
def stub2 : Reset.Args :=
  ⟨1, 0x3e00, Bare.base 0x00100513 (.addi 10 0 1), Bare.base 0x03e00597 (.auipc 11 0x3e00),
    rfl, rfl, rfl, rfl⟩
def stub4 : Reset.Args :=
  ⟨3, 0x7e00, Bare.base 0x00300513 (.addi 10 0 3), Bare.base 0x07e00597 (.auipc 11 0x7e00),
    rfl, rfl, rfl, rfl⟩
def stub8 : Reset.Args :=
  ⟨7, 0xfe00, Bare.base 0x00700513 (.addi 10 0 7), Bare.base 0x0fe00597 (.auipc 11 0xfe00),
    rfl, rfl, rfl, rfl⟩

section
variable [platform : Board] {dt : File} {pa : PAddr} (i : Runtime.Input machine dt pa 0x200000)
    (k : Fin i.config.harts) (a : Reset.Args)

def Execution : Prop :=
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx],
    i.bootToRust (GF := GF) k a image ∧ i.bootToCall (GF := GF) k a image ∧
    i.bootToTree (GF := GF) k a image ∧ i.bootToOnce (GF := GF) k a image ∧
    i.bootToChosen (GF := GF) k a image ∧ i.bootToFind (GF := GF) k a image

theorem execute [Reset.StubWindow] (h : i.Stub k a) (fits : image.fits i.config = true) :
    Execution i k a := by
  intro hlc GF gs ctx
  have hc : Runtime.FindCode image := linked.onBoard
  exact ⟨i.witness k a h image hc.toAssembly fits, i.consoleWitness k a h image hc.toConsole fits,
    i.treeWitness k a h image hc.toParser fits, i.onceWitness k a h image hc.toOnceCode fits,
    i.chosenWitness k a h image hc.toChosenCode fits, i.findWitness k a h image hc fits⟩

def ThroughFormat (blocks distinct : Nat) : Prop :=
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx],
    i.bootTo k a image (i.formatPoint (GF := GF) k image blocks) ∧ i.Result k image blocks distinct

theorem verify [Reset.StubWindow] (h : i.Stub k a) (fits : image.fits i.config = true)
    {n count : Nat} (check : i.checkBoot k image 200000 = some (n, count)) :
    ThroughFormat i k a n count := by
  intro hlc GF gs ctx
  exact i.bootFormat k a h fullCode.onBoard fits check
end

section
local instance : Board := ⟨board 1 128, supported1⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl
theorem args1 : one.Stub ⟨0, by decide⟩ Reset.reference := by constructor <;> decide +kernel
theorem checked1 : one.checkBoot ⟨0, by decide⟩ image 200000 = some (64415, 4391) := by decide +native
theorem format1 : ThroughFormat one ⟨0, by decide⟩ Reset.reference 64415 4391 :=
  verify _ _ _ args1 (by decide +kernel) checked1
end

section
local instance : Board := ⟨board 2 64, supported2⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl
theorem args2 : two.Stub ⟨1, by decide⟩ stub2 := by constructor <;> decide +kernel
theorem run2 : Execution two ⟨1, by decide⟩ stub2 :=
  execute _ _ _ args2 small.placement
theorem checked2 : two.checkBoot ⟨1, by decide⟩ image 200000 = some (80239, 4557) := by decide +native
theorem format2 : ThroughFormat two ⟨1, by decide⟩ stub2 80239 4557 :=
  verify _ _ _ args2 small.placement checked2

/-- Start from the files and the encoded firmware arguments alone.
Reuse checked2 after reducing only the input contract in the kernel. -/
theorem raw2 : Runtime.checkStub image dt2 0x200000 stub2 200000 = some (80239,4557) := by
  have sel : Runtime.selectHart machine dt2 stub2.blob 0x200000 stub2.hid.toNat =
      some ⟨two,⟨1,by decide⟩,rfl⟩ := by kernel_rfl
  unfold Runtime.checkStub Runtime.checkDevice
  rw [ite_eq_left ⟨args2.program,args2.handler⟩, sel, Option.bind_some]
  rw [ite_eq_left ⟨small.placement,args2.reserved,by decide +kernel⟩]
  exact checked2

theorem fromFiles {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
    ∃ s : Runtime.Selection machine dt2 stub2.blob 0x200000 stub2.hid.toNat,
      s.input.bootTo s.index stub2 image (s.input.formatPoint (GF := GF) s.index image 80239) ∧
      s.input.Result s.index image 80239 4557 :=
  Runtime.fromStub fullCode.onBoard raw2

example : Runtime.checkStub image dt2 0x200000 stub2 0 = none := by kernel_rfl

end

section
/-- An in-memory variant of the 4-hart fixture. Replace the bank size
with 96 MiB and the status of cpu@1 with "fail". The FDT offsets, CPU
nodes and referenced phandles are preserved. Chunks are little-endian. -/
def sparse : File :=
  let c := dt4.chunks.headD 0
  let size := c - (2 <<< (8 * 556))
  let status := size - ((0x79616b6f - 0x6c696166) <<< (8 * 1096))
  {dt4 with chunks := status :: dt4.chunks.tail}

theorem variant :
    dt4.byte 556 = 8 ∧ sparse.byte 556 = 6 ∧
    (List.range 4).map (fun n => dt4.byte (1096+n)) = Runtime.Fdt.ascii "okay" ∧
    (List.range 4).map (fun n => sparse.byte (1096+n)) = Runtime.Fdt.ascii "fail" ∧
    Runtime.discover sparse = some ⟨(board 5 96).ram, [0,2,3]⟩ := by decide +kernel

local instance : Board where
  hw := board 5 96
  compatible := ⟨⟨by decide, by decide, ⟨by decide, by decide⟩, by decide⟩,
    by decide, by decide, by decide⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl

def stub3 : Reset.Args :=
  ⟨2, 0x5e00, Bare.base 0x00200513 (.addi 10 0 2), Bare.base 0x05e00597 (.auipc 11 0x5e00),
    rfl, rfl, rfl, rfl⟩

theorem checked3 : Runtime.checkDevice image sparse 0x85e00000 0x200000 2 200000 =
    some (104260,4562) := by decide +native

theorem supervisor3 {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
    ∃ s : Runtime.Selection machine sparse 0x85e00000 0x200000 2,
      s.input.supervisorTo s.index image (s.input.formatPoint (GF := GF) s.index image 104260) ∧
      s.input.Result s.index image 104260 4562 :=
  Runtime.fromDevice fullCode.onBoard checked3

theorem format3 {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
    ∃ s : Runtime.Selection machine sparse stub3.blob 0x200000 stub3.hid.toNat,
      s.input.bootTo s.index stub3 image (s.input.formatPoint (GF := GF) s.index image 104260) ∧
      s.input.Result s.index image 104260 4562 := by
  refine Runtime.fromStub (budget := 200000) fullCode.onBoard ?_
  unfold Runtime.checkStub
  rw [ite_eq_left (by decide +kernel)]
  exact checked3

example : Runtime.checkDevice image sparse 0x85e00000 0x200000 1 200000 = none := by kernel_rfl
end

section
local instance : Board := ⟨board 4 128, supported4⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl
theorem run4 : Execution four ⟨3, by decide⟩ stub4 :=
  execute _ _ _ (by constructor <;> decide +kernel) middle.placement
theorem checked4 : four.checkBoot ⟨3, by decide⟩ image 200000 = some (110793, 4557) := by decide +native
theorem format4 : ThroughFormat four ⟨3, by decide⟩ stub4 110793 4557 :=
  verify _ _ _ (by constructor <;> decide +kernel) middle.placement checked4
end

section
local instance : Board := ⟨board 8 256, supported8⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl
theorem run8 : Execution eight ⟨7, by decide⟩ stub8 :=
  execute _ _ _ (by constructor <;> decide +kernel) big.placement
theorem checked8 : eight.checkBoot ⟨7, by decide⟩ image 200000 = some (171901, 4557) := by decide +native
theorem format8 : ThroughFormat eight ⟨7, by decide⟩ stub8 171901 4557 :=
  verify _ _ _ (by constructor <;> decide +kernel) big.placement checked8
end

section
/-- Increase the hardware capacity while keeping the exact same DTB,
ELF, firmware and boot hart as run2. -/
def expanded := board 32 (512 * 1024)
local instance : Board where
  hw := expanded
  compatible := ⟨⟨by decide, by decide, ⟨by decide, by decide⟩, by decide⟩,
    by decide, by decide, by decide⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl

def limited := two.expand expanded (by decide) ⟨by decide, by decide⟩
theorem runExpanded : Execution limited ⟨1, by decide⟩ stub2 :=
  execute _ _ _ (args2.expand expanded (by decide) ⟨by decide, by decide⟩) small.placement

/-- Changing only the hardware limits needs no new native search. -/
theorem formatExpanded : ThroughFormat limited ⟨1, by decide⟩ stub2 80239 4557 :=
  verify _ _ _ (args2.expand expanded (by decide) ⟨by decide, by decide⟩) small.placement checked2
end

open Lean in
run_cmd do
  for (name, source) in [(``format1, ``checked1), (``format2, ``checked2), (``format3, ``checked3),
      (``format4, ``checked4), (``format8, ``checked8), (``formatExpanded, ``checked2),
      (``fromFiles, ``checked2), (``supervisor3, ``checked3)] do
    let deps ← Lean.collectAxioms name
    if deps.contains ``sorryAx then throwError "{name} depends on sorryAx"
    let localDeps := deps.filter fun n => n.toString.startsWith "M0."
    unless localDeps.size == 1 &&
        localDeps.all (fun d => d.toString.startsWith (source.toString ++ "._native.decide.")) do
      throwError "unexpected client axioms in {name} {localDeps}"
    logInfo m!"{name} checked using {localDeps}"

end M0.ConfigChecks
