import M0
import MachCSL.Binary.Embed

/-! Optional regression on four QEMU device trees, one synthetic variant and one ELF.
See docs/m0.md for the dump commands. The tests check the reset PMA and
the path to fmt::write. Each tree has two independent prefix regressions. Both omit the boot
hart slot and use native reduction. One checks a partial DTB view up to
the AP call. The second stops at the allocator call, just after ISA detection. Every boot hart
reuses the same proof per tree. The byte/layout checks, local iterator
certificates and the general proofs remain kernel checked. -/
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
  select : Runtime.Geometry.Selection.SelectOK (layoutFor b)
  scan : FrameMeta.ScanOK b (layoutFor b).regions

local macro "check_config" : tactic =>
  `(tactic| exact ⟨by kernel_rfl,by decide +kernel,by constructor <;> decide +kernel,
    by decide +kernel,by decide +kernel,
    Runtime.Geometry.Suitable.mergeOK (by decide +kernel) (by constructor <;> decide +kernel) (by decide),
    Runtime.Geometry.Suitable.selectOK (by decide +kernel) (by constructor <;> decide +kernel)
      (by decide),
    Runtime.Geometry.Suitable.scanOK (by decide +kernel) (by constructor <;> decide +kernel) (by decide)⟩)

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

/-- Keep all bytes except the values of /cpus/timebase-frequency and
/chosen/rng-seed. These offsets are specific to the QEMU dumps. The
proof checks that the program really runs with both holes. -/
def slices (dt : File) (cpus : Nat) : Runtime.View.Pieces :=
  let seed := 1036 + 432 * cpus
  [ ⟨0,620⟩, ⟨624,seed-624⟩, ⟨seed+32,dt.size-(seed+32)⟩ ]

section
local instance : Board := ⟨board 1 128, supported1⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl
theorem args1 : one.Stub ⟨0, by decide⟩ Reset.reference := by constructor <;> decide +kernel
theorem survey1 : one.surveyTemplate (slices dt1 1) image 200000 =
    some (64350,4391) := by decide +native
theorem prefix1 : one.callTemplate (slices dt1 1) image 200000 = some 64350 :=
  one.survey_call survey1
theorem template1 : one.template (slices dt1 1) image 200000 = some (64415,4391) :=
  one.survey_format (by decide +kernel) (by decide) survey1 (by decide +kernel)
theorem common1 : one.uniform image 200000 = some (64415, 4391) :=
  one.template_sound template1
theorem checked1 : one.checkBoot ⟨0, by decide⟩ image 200000 = some (64415, 4391) :=
  one.uniform_sound _ common1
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
theorem survey2 : two.surveyTemplate (slices dt2 2) image 200000 =
    some (79089,4557) := by decide +native
theorem prefix2 : two.callTemplate (slices dt2 2) image 200000 = some 79089 :=
  two.survey_call survey2
theorem template2 : two.template (slices dt2 2) image 200000 = some (80239,4557) :=
  two.survey_format (by decide +kernel) (by decide) survey2 (by decide +kernel)
theorem common2 : two.uniform image 200000 = some (80239, 4557) :=
  two.template_sound template2
theorem checked2 : two.checkBoot ⟨1, by decide⟩ image 200000 = some (80239, 4557) :=
  two.uniform_sound _ common2
theorem format2 : ThroughFormat two ⟨1, by decide⟩ stub2 80239 4557 :=
  verify _ _ _ args2 small.placement checked2

/-- Start from the files and the encoded firmware arguments alone.
Reuse checked2 after reducing only the input contract in the kernel. -/
theorem raw2 : Runtime.checkStub image dt2 0x200000 stub2 200000 = some (80239,4557) := by
  rw [two.checkStub_eq ⟨1, by decide⟩ stub2 args2 small.placement 200000]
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
nodes and referenced phandles are preserved. -/
def sparse : File :=
  let sized := Runtime.Reloc.Family.withBank dt4 ⟨0x80000000,96 * 2^20⟩
  (Runtime.Reloc.Family.withStatus sized 1 false).get (by decide +kernel)

theorem variant :
    Runtime.discover sparse = some ⟨(board 5 96).ram, [0,2,3]⟩ ∧
    Runtime.Reloc.Child.Route.flags sparse = some [true,false,true,true] ∧
    ((Runtime.Reloc.Family.cpuNode sparse 1).bind fun x =>
      Runtime.Fdt.stringProp sparse x "status") = some (Runtime.Fdt.ascii "fail") := by decide +kernel

theorem supported3 : (board 5 96).SailCompatible := ⟨⟨by decide, by decide, ⟨by decide, by decide⟩, by decide⟩,
    by decide, by decide, by decide⟩
local instance : Board := ⟨board 5 96, supported3⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl

def three : Runtime.Input (board 5 96) sparse 0x85e00000 0x200000 where
  resources := ⟨(board 5 96).ram, [0,2,3]⟩
  decoded := variant.1
  placement := by decide
  distinct := by decide
  present := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  supported := ⟨by constructor <;> decide +kernel, by decide, ⟨by decide,by decide⟩⟩

def stub3 : Reset.Args :=
  ⟨2, 0x5e00, Bare.base 0x00200513 (.addi 10 0 2), Bare.base 0x05e00597 (.auipc 11 0x5e00),
    rfl, rfl, rfl, rfl⟩

theorem survey3 : three.surveyTemplate (slices sparse 4) image 200000 =
    some (102572,4562) := by decide +native
theorem prefix3 : three.callTemplate (slices sparse 4) image 200000 = some 102572 :=
  three.survey_call survey3
theorem template3 : three.template (slices sparse 4) image 200000 = some (104260,4562) :=
  three.survey_format (by decide +kernel) (by decide) survey3 (by decide +kernel)
theorem common3 : three.uniform image 200000 = some (104260,4562) :=
  three.template_sound template3

theorem checked3 : Runtime.checkDevice image sparse 0x85e00000 0x200000 2 200000 =
    some (104260,4562) := by
  let k : Fin three.config.harts := ⟨1, by decide⟩
  change Runtime.checkDevice image sparse 0x85e00000 0x200000 (three.hart k).val 200000 = _
  rw [three.checkDevice_eq k (img := image) (by decide +kernel) (by decide) (by decide)]
  exact three.uniform_sound k common3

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
theorem survey4 : four.surveyTemplate (slices dt4 4) image 200000 =
    some (108567,4557) := by decide +native
theorem prefix4 : four.callTemplate (slices dt4 4) image 200000 = some 108567 :=
  four.survey_call survey4
theorem template4 : four.template (slices dt4 4) image 200000 = some (110793,4557) :=
  four.survey_format (by decide +kernel) (by decide) survey4 (by decide +kernel)
theorem common4 : four.uniform image 200000 = some (110793, 4557) :=
  four.template_sound template4
theorem checked4 : four.checkBoot ⟨3, by decide⟩ image 200000 = some (110793, 4557) :=
  four.uniform_sound _ common4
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
theorem survey8 : eight.surveyTemplate (slices dt8 8) image 200000 =
    some (167523,4557) := by decide +native
theorem prefix8 : eight.callTemplate (slices dt8 8) image 200000 = some 167523 :=
  eight.survey_call survey8
theorem template8 : eight.template (slices dt8 8) image 200000 = some (171901,4557) :=
  eight.survey_format (by decide +kernel) (by decide) survey8 (by decide +kernel)
theorem common8 : eight.uniform image 200000 = some (171901, 4557) :=
  eight.template_sound template8
theorem checked8 : eight.checkBoot ⟨7, by decide⟩ image 200000 = some (171901, 4557) :=
  eight.uniform_sound _ common8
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

/- The file certificate can be reused across all of these placements
without evaluating the dispatcher at a new physical address. -/
theorem launches :
    Runtime.stubFits (board 1 128) image dt1 0x200000 Reset.reference 1 = true ∧
    Runtime.stubFits (board 2 64) image dt2 0x200000 stub2 2 = true ∧
    Runtime.stubFits (board 5 96) image sparse 0x200000 stub3 3 = true ∧
    Runtime.stubFits (board 4 128) image dt4 0x200000 stub4 4 = true ∧
    Runtime.stubFits (board 8 256) image dt8 0x200000 stub8 8 = true := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals kernel_rfl

-- Move the DTB, change the boot hart and shorten the firmware reservation.
example : Runtime.deviceFits (board 2 64) image dt2 0x83c00000 0x100000 0 2 = true := by kernel_rfl
example : Runtime.deviceFits expanded image dt2 0x83c00000 0x200000 1 2 = true := by kernel_rfl

-- A missing trailing page, failed hart and incorrect count must all fail.
example : Runtime.deviceFits (board 2 64) image dt2 0x83ffe000 0x200000 1 2 = false := by kernel_rfl
example : Runtime.deviceFits (board 5 96) image sparse 0x85e00000 0x200000 1 3 = false := by kernel_rfl
example : Runtime.stubFits (board 5 96) image sparse 0x200000 stub3 4 = false := by kernel_rfl

/-- Inclusive endpoints for the launch checks, with the same firmware
reservation as above. Each interval covers every enabled boot hart. -/
theorem ranges :
    Runtime.DtbPlacement.bounds image dt1 one.resources 0x200000 = ⟨0x84147000,0x87ffd000,none⟩ ∧
    Runtime.DtbPlacement.bounds image dt2 two.resources 0x200000 = ⟨0x82147000,0x83ffd000,none⟩ ∧
    Runtime.DtbPlacement.bounds image sparse three.resources 0x200000 = ⟨0x83147000,0x85ffd000,none⟩ ∧
    Runtime.DtbPlacement.bounds image dt4 four.resources 0x200000 = ⟨0x84147000,0x87ffd000,none⟩ ∧
    Runtime.DtbPlacement.bounds image dt8 eight.resources 0x200000 = ⟨0x88147000,0x8fffd000,none⟩ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals kernel_rfl

theorem dualPlacement (q : PAddr) (k : Fin two.config.harts) :
    Runtime.deviceFits (board 2 64) image dt2 q 0x200000 (two.hart k).val 2 = true ↔
      q.toNat % 4096 = 0 ∧ 0x82147000 ≤ q.toNat ∧ q.toNat ≤ 0x83ffd000 := by
  have h := Runtime.DtbPlacement.deviceFits_at (q := q) two k small.placement
    (by decide) (by decide +kernel)
  rw [ranges.2.1] at h
  exact h

/-- Concrete DTB placements with their exact dynamic and static counts.
The number of physical harts, firmware reservation, selected index, and
physical hart ID are not part of a fixture. -/
inductive Fixture : File → PAddr → Nat → Nat → Prop
  | qemu1 : Fixture dt1 0x87e00000 64415 4391
  | qemu2 : Fixture dt2 0x83e00000 80239 4557
  | varied : Fixture sparse 0x85e00000 104260 4562
  | qemu4 : Fixture dt4 0x87e00000 110793 4557
  | qemu8 : Fixture dt8 0x8fe00000 171901 4557

section
variable [platform : Board] {dt : File} {pa : PAddr} {fw n count : Nat}
    (f : Fixture dt pa n count) (i : Runtime.Input machine dt pa fw) (k : Fin i.config.harts)
include f

theorem allHarts (budget : Nat) :
    i.checkBoot k image budget = if n ≤ budget then some (n,count) else none := by
  apply i.uniform_exact k (budget := 200000)
  cases f with
  | qemu1 => exact (i.uniform_onBoard (other := ⟨_,supported1⟩) one _ _).trans common1
  | qemu2 => exact (i.uniform_onBoard (other := ⟨_,supported2⟩) two _ _).trans common2
  | varied => exact (i.uniform_onBoard (other := ⟨_,supported3⟩) three _ _).trans common3
  | qemu4 => exact (i.uniform_onBoard (other := ⟨_,supported4⟩) four _ _).trans common4
  | qemu8 => exact (i.uniform_onBoard (other := ⟨_,supported8⟩) eight _ _).trans common8

variable [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx]

theorem bootAny (a : Reset.Args) (args : i.Stub k a) (fits : image.fits i.config = true) :
    i.bootTo k a image (i.formatPoint (GF := GF) k image n) ∧ i.Result k image n count :=
  i.bootFormat k a args fullCode.onBoard fits
    ((allHarts f i k n).trans (ite_eq_left (Nat.le_refl n)))

theorem supervisorAny (fits : image.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) :
    i.supervisorTo k image (i.formatPoint (GF := GF) k image n) ∧ i.Result k image n count :=
  i.supervisorFormat k fullCode.onBoard fits reserved mapped
    ((allHarts f i k n).trans (ite_eq_left (Nat.le_refl n)))

end

/-- The input may differ inside the omitted fields, as long as the
decoded bank and enabled hart count remain unchanged. -/
structure Matches (ref : File) (base : BootConfig) (nodes : Nat) (dt : File) (b : BootConfig) : Prop where
  size : ref.size = dt.size
  ram : base.ram = b.ram
  harts : base.harts = b.harts
  header : Runtime.SameHeader ref dt
  bytes : Runtime.View.agree (slices ref nodes) ref dt

inductive Family (dt : File) : BootConfig → PAddr → Nat → Nat → Prop
  | from1 {cfg} : Matches dt1 one.config 1 dt cfg → Family dt cfg 0x87e00000 64415 4391
  | from2 {cfg} : Matches dt2 two.config 2 dt cfg → Family dt cfg 0x83e00000 80239 4557
  | from3 {cfg} : Matches sparse three.config 4 dt cfg → Family dt cfg 0x85e00000 104260 4562
  | from4 {cfg} : Matches dt4 four.config 4 dt cfg → Family dt cfg 0x87e00000 110793 4557
  | from8 {cfg} : Matches dt8 eight.config 8 dt cfg → Family dt cfg 0x8fe00000 171901 4557

section
variable [platform : Board] {dt : File} {pa : PAddr} {fw n count : Nat}
    (i : Runtime.Input machine dt pa fw) (k : Fin i.config.harts)
    (f : Family dt i.config pa n count)
include f

theorem matching (budget : Nat) :
    i.checkBoot k image budget = if n ≤ budget then some (n,count) else none := by
  apply i.uniform_exact k (budget := 200000)
  cases f with
  | from1 h =>
    exact Runtime.Input.fromTemplate (platform := ⟨_,supported1⟩) (other := platform)
      (xs := slices dt1 1) one i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ template1
  | from2 h =>
    exact Runtime.Input.fromTemplate (platform := ⟨_,supported2⟩) (other := platform)
      (xs := slices dt2 2) two i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ template2
  | from3 h =>
    exact Runtime.Input.fromTemplate (platform := ⟨_,supported3⟩) (other := platform)
      (xs := slices sparse 4) three i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ template3
  | from4 h =>
    exact Runtime.Input.fromTemplate (platform := ⟨_,supported4⟩) (other := platform)
      (xs := slices dt4 4) four i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ template4
  | from8 h =>
    exact Runtime.Input.fromTemplate (platform := ⟨_,supported8⟩) (other := platform)
      (xs := slices dt8 8) eight i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ template8

theorem matchingPrefix :
    Runtime.Geometry.Suitable i.config ∧
    ∃ m, n = m + Runtime.Metadata.suffixBlocks i.config ∧
      Runtime.Metadata.AtCall i.config (i.commonStart image) m := by
  cases f with
  | from1 h =>
    exact Runtime.Input.familyCall (platform := ⟨_,supported1⟩) (other := platform)
      (xs := slices dt1 1) one i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ prefix1
      (by decide +kernel) (by decide +kernel)
  | from2 h =>
    exact Runtime.Input.familyCall (platform := ⟨_,supported2⟩) (other := platform)
      (xs := slices dt2 2) two i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ prefix2
      (by decide +kernel) (by decide +kernel)
  | from3 h =>
    exact Runtime.Input.familyCall (platform := ⟨_,supported3⟩) (other := platform)
      (xs := slices sparse 4) three i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ prefix3
      (by decide +kernel) (by decide +kernel)
  | from4 h =>
    exact Runtime.Input.familyCall (platform := ⟨_,supported4⟩) (other := platform)
      (xs := slices dt4 4) four i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ prefix4
      (by decide +kernel) (by decide +kernel)
  | from8 h =>
    exact Runtime.Input.familyCall (platform := ⟨_,supported8⟩) (other := platform)
      (xs := slices dt8 8) eight i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ prefix8
      (by decide +kernel) (by decide +kernel)

theorem matchingCopies (mapped : pa.toNat + 40 ≤ 2^39) :
    ∃ m, n = m + Runtime.Metadata.suffixBlocks i.config ∧ i.CopiesFrom k image m := by
  obtain ⟨h,m,eq,exec⟩ := matchingPrefix i f
  exact ⟨m,eq,(i.fromCall k h mapped exec).2⟩

theorem matchingFormat [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (a : Reset.Args) (args : i.Stub k a)
    (fits : image.fits i.config = true) :
    i.bootTo k a image (i.formatPoint (GF := GF) k image n) ∧ i.Result k image n count :=
  i.bootFormat k a args fullCode.onBoard fits
    ((matching i k f n).trans (ite_eq_left (Nat.le_refl n)))

end

section
local instance : Board := ⟨board 2 64, supported2⟩

/-- The same DTB is loadable with only its two rounded pages reserved.
In that placement the final free interval is empty, so a six-entry
report is impossible for any budget, ELF or choice of boot hart. -/
def tight := input 2 64 dt2 0x83ffe000 (by decide +kernel) (by decide)
    (by constructor <;> decide +kernel)
theorem tightFits : image.fits tight.config = true := by decide +kernel
theorem noSixRegions (k : Fin tight.config.harts) (img : Image) (budget : Nat) :
    tight.checkBoot k img budget = none :=
  tight.noReport k (Or.inl (by decide +kernel)) img budget

end


/- An independent proof that starts symbolic reasoning before count_processors
knows how many usable CPUs it will see. Only the search for this earlier
call site uses native reduction. All lookup and iteration certificates
below are checked by the Lean kernel. -/
namespace Children
open Runtime.Reloc.Child

theorem linkedIsa : Runtime.Reloc.Isa.roOK (Early.roBytes image) = true := by decide +kernel

elab "cpu_plan1%" : term => Runtime.Reloc.proposeRoute image dt1
elab "cpu_plan2%" : term => Runtime.Reloc.proposeRoute image dt2
elab "cpu_plan3%" : term => Runtime.Reloc.proposeRoute image sparse
elab "cpu_plan4%" : term => Runtime.Reloc.proposeRoute image dt4
elab "cpu_plan8%" : term => Runtime.Reloc.proposeRoute image dt8

def plan1 : Route := cpu_plan1%
def plan2 : Route := cpu_plan2%
def plan3 : Route := cpu_plan3%
def plan4 : Route := cpu_plan4%
def plan8 : Route := cpu_plan8%

/-- Require the symbolic proof for all CPU calls, including the disabled
slot, and require the parametric topology loop for cpu-map. -/
def sharedCalls (dt : File) (plan : Route) :=
  !plan.children.items.isEmpty &&
    Runtime.Reloc.Pattern.covered image dt plan.children.items true

theorem sharedIterator :
    sharedCalls dt1 plan1 && sharedCalls dt2 plan2 && sharedCalls sparse plan3 &&
    sharedCalls dt4 plan4 && sharedCalls dt8 plan8 := by
  decide +kernel

-- Check each lookup independently to bound the peak memory required
-- to reduce the ELF and the read observations for one layout.
-- The memory search observes the cell counts, but stops before reading reg.
private def sharedMemory (dt : File) := Runtime.Reloc.Pattern.Discovery.fits image dt

example : sharedMemory dt1 = true := by kernel_rfl
example : sharedMemory dt2 = true := by kernel_rfl
example : sharedMemory sparse = true := by kernel_rfl
example : sharedMemory dt4 = true := by kernel_rfl
example : sharedMemory dt8 = true := by kernel_rfl
example : sharedMemory (Runtime.Reloc.Family.Edit.put dt2 79 1) = false := by kernel_rfl

private def sharedSearch (dt : File) (plan : Route) :=
  Runtime.Reloc.Pattern.Search.fits image dt plan.children.parent plan.children.start plan.lookupBlocks

example : sharedSearch dt1 plan1 = true := by kernel_rfl
example : sharedSearch dt2 plan2 = true := by kernel_rfl
example : sharedSearch sparse plan3 = true := by kernel_rfl
example : sharedSearch dt4 plan4 = true := by kernel_rfl
example : sharedSearch dt8 plan8 = true := by kernel_rfl

/-- A changed token, an incorrect return cursor and a wrong block count
must all fail the fast check. -/
def rejectsChanges : Bool :=
  match plan2.children.items.head? with
  | none => false
  | some x =>
    let s := x.step
    let broken := Runtime.Reloc.Family.Edit.put dt2 (s.name dt2 - 1) 0
    !Runtime.Reloc.Pattern.fits image broken true s &&
    !Runtime.Reloc.Pattern.fits image dt2 true {s with stop := s.stop + 4} &&
    !Runtime.Reloc.Pattern.fits image dt2 true {s with blocks := s.blocks + 1}

example : rejectsChanges = true := by kernel_rfl

/-- The topology proof must observe both closing tokens, including the
one after the last core. It cannot accept a shorter list of cores. -/
def rejectsTopologyChanges : Bool :=
  match plan2.children.items.getLast? with
  | none => false
  | some x =>
    let s := x.step
    let changed := Runtime.Reloc.Family.Edit.put dt2 (Runtime.Fdt.word dt2 8 + s.stop - 1) 1
    Runtime.Reloc.Pattern.Topology.fits image dt2 false s &&
      !Runtime.Reloc.Pattern.Topology.fits image changed false s &&
      !Runtime.Reloc.Pattern.Topology.check image dt2 s [.one] &&
      !Runtime.Reloc.Pattern.Topology.fits image dt2 true s

example : rejectsTopologyChanges = true := by kernel_rfl

def checkCpu (dt : File) (x : Item) :=
  match x.kind with
  | .topology => true
  | .cpu _ =>
    Runtime.Reloc.Isa.supports image dt x.step.props &&
      Runtime.Reloc.acceptsCpu image dt x.step.props &&
      Runtime.Reloc.cpuName dt (x.step.name dt) x.step.length

def checkNodes (dt : File) (plan : Route) :=
  Runtime.Node.Descendant.supportedChild image dt &&
    plan.children.items.all (checkCpu dt)

theorem allNodes :
    checkNodes dt1 plan1 && checkNodes dt2 plan2 && checkNodes dt4 plan4 && checkNodes dt8 plan8 := by
  decide +kernel

private theorem cons_ok {dt : File} {parent expected n pos : Nat} {first : Bool}
    {x : Item} {xs : List Item}
    (head : Runtime.Reloc.Pattern.valid image dt first parent pos x = true)
    (tail : Runtime.Reloc.Child.verify image dt parent expected xs false x.step.stop (n+x.kind.delta) = true) :
    Runtime.Reloc.Child.verify image dt parent expected (x::xs) first pos n = true := by
  rw [Runtime.Reloc.Pattern.valid_eq] at head
  exact Bool.and_eq_true_iff.mpr ⟨head,tail⟩

local macro "check_children" : tactic => `(tactic|
  (refine Bool.and_eq_true_iff.mpr ⟨by as_aux_lemma => kernel_rfl, ?_⟩
   refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
   repeat' refine cons_ok (by as_aux_lemma => kernel_rfl) ?_
   kernel_rfl))

section
variable [platform : Board] [Reset.StubWindow] {dt : File} {pa : PAddr}
    (i : Runtime.Input machine dt pa 0x200000)

/-- Use the same route for every boot hart and every compatible stub. -/
def FromCount (n : Nat) : Prop :=
  ∀ (k : Fin i.config.harts) (a : Reset.Args), i.Stub k a →
    ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx],
    ∃ steps, i.bootTo k a image
      (i.formatPoint (GF := GF) k image (n+steps+Runtime.Metadata.suffixBlocks i.config)) ∧
      (∃ count, i.Result k image (n+steps+Runtime.Metadata.suffixBlocks i.config) count) ∧
      i.CopiesFrom k image (n+steps)

theorem proveRoute {n : Nat} {q : Route} (fits : image.fits i.config = true)
    (h : Runtime.Geometry.Suitable i.config)
    (pref : i.untilAllocator image 200000 = some n)
    (valid : q.valid image dt i.config.harts = true) :
    FromCount i (n+Runtime.Geometry.Selection.toCpus i.config) := by
  intro k a args hlc GF gs ctx
  have ok := i.geometryFits h fullCode.onBoard.tailLayout fits
  have ready := i.reachFromAllocator h ok pref
  obtain ⟨steps,call⟩ := i.callFromCpus h ok args.mapped ready valid
  exact ⟨steps,i.bootFromCall k a args fullCode.onBoard fits h call⟩
end

section
local instance : Board := ⟨board 1 128, supported1⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl

theorem route1 : plan1.valid image dt1 1 = true := by check_children
theorem before1 : one.untilAllocator image 200000 = some 58821 := by decide +native
theorem probe1 :
    one.ISAProbe image (Runtime.Input.regionBlocks 10675 23654 5338) 9126 :=
  one.probeOfPrefix (by decide +kernel) before1
theorem afterRegions1 :
    one.AfterRegions image (Runtime.Input.regionBlocks 10675 23654 5338) 9179 :=
  one.afterRegionsOfProbe (by decide +kernel) (by decide +kernel) probe1
theorem format1 : FromCount one 58874 :=
  proveRoute one (by decide +kernel) (by decide +kernel) before1 route1
end

section
local instance : Board := ⟨board 2 64, supported2⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl

theorem route2 : plan2.valid image dt2 2 = true := by check_children
theorem before2 : two.untilAllocator image 200000 = some 70861 := by decide +native
theorem probe2 :
    two.ISAProbe image (Runtime.Input.regionBlocks 12945 25924 6473) 15491 :=
  two.probeOfPrefix (by decide +kernel) before2
theorem afterRegions2 :
    two.AfterRegions image (Runtime.Input.regionBlocks 12945 25924 6473) 15544 :=
  two.afterRegionsOfProbe (by decide +kernel) (by decide +kernel) probe2
theorem format2 : FromCount two 70914 :=
  proveRoute two (by decide +kernel) (by decide +kernel) before2 route2
end

section
local instance : Board := ⟨board 5 96, supported3⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl

theorem route3 : plan3.valid image sparse 3 = true := by check_children
theorem before3 : three.untilAllocator image 200000 = some 90113 := by decide +native
theorem probe3 :
    three.ISAProbe image (Runtime.Input.regionBlocks 17485 30464 8743) 23393 :=
  three.probeOfPrefix (by decide +kernel) before3
theorem afterRegions3 :
    three.AfterRegions image (Runtime.Input.regionBlocks 17485 30464 8743) 23446 :=
  three.afterRegionsOfProbe (by decide +kernel) (by decide +kernel) probe3
theorem format3 : FromCount three 90166 :=
  proveRoute three (by decide +kernel) (by decide +kernel) before3 route3
end

section
local instance : Board := ⟨board 4 128, supported4⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl

theorem route4 : plan4.valid image dt4 4 = true := by check_children
theorem before4 : four.untilAllocator image 200000 = some 94941 := by decide +native
theorem probe4 :
    four.ISAProbe image (Runtime.Input.regionBlocks 17485 30464 8743) 28221 :=
  four.probeOfPrefix (by decide +kernel) before4
theorem afterRegions4 :
    four.AfterRegions image (Runtime.Input.regionBlocks 17485 30464 8743) 28274 :=
  four.afterRegionsOfProbe (by decide +kernel) (by decide +kernel) probe4
theorem format4 : FromCount four 94994 :=
  proveRoute four (by decide +kernel) (by decide +kernel) before4 route4
end

section
local instance : Board := ⟨board 8 256, supported8⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl

theorem route8 : plan8.valid image dt8 8 = true := by check_children
theorem before8 : eight.untilAllocator image 200000 = some 143101 := by decide +native
theorem probe8 :
    eight.ISAProbe image (Runtime.Input.regionBlocks 26565 39544 13283) 53681 :=
  eight.probeOfPrefix (by decide +kernel) before8
theorem afterRegions8 :
    eight.AfterRegions image (Runtime.Input.regionBlocks 26565 39544 13283) 53734 :=
  eight.afterRegionsOfProbe (by decide +kernel) (by decide +kernel) probe8
theorem format8 : FromCount eight 143154 :=
  proveRoute eight (by decide +kernel) (by decide +kernel) before8 route8
end

end Children

open Lean in
run_cmd do
  for (name, source) in [(``format1, ``survey1), (``format2, ``survey2), (``format3, ``survey3),
      (``format4, ``survey4), (``format8, ``survey8), (``formatExpanded, ``survey2),
      (``fromFiles, ``survey2), (``supervisor3, ``survey3),
      (``Children.format1, ``Children.before1), (``Children.format2, ``Children.before2),
      (``Children.format3, ``Children.before3), (``Children.format4, ``Children.before4),
      (``Children.format8, ``Children.before8),
      (``Children.probe1, ``Children.before1), (``Children.probe2, ``Children.before2),
      (``Children.probe3, ``Children.before3), (``Children.probe4, ``Children.before4),
      (``Children.probe8, ``Children.before8),
      (``Children.afterRegions1, ``Children.before1), (``Children.afterRegions2, ``Children.before2),
      (``Children.afterRegions3, ``Children.before3), (``Children.afterRegions4, ``Children.before4),
      (``Children.afterRegions8, ``Children.before8)] do
    let deps ← Lean.collectAxioms name
    if deps.contains ``sorryAx then throwError "{name} depends on sorryAx"
    let localDeps := deps.filter fun n => n.toString.startsWith "M0."
    unless localDeps.size == 1 &&
        localDeps.all (fun d => d.toString.startsWith (source.toString ++ "._native.decide.")) do
      throwError "unexpected client axioms in {name} {localDeps}"
    logInfo m!"{name} checked using {localDeps}"
  for name in [``allHarts, ``bootAny, ``supervisorAny, ``matching, ``matchingPrefix, ``matchingCopies, ``matchingFormat] do
    let deps ← Lean.collectAxioms name
    if deps.contains ``sorryAx then throwError "{name} depends on sorryAx"
    let localDeps := deps.filter fun n => n.toString.startsWith "M0."
    let sources := [``survey1,``survey2,``survey3,``survey4,``survey8]
    unless localDeps.size == sources.length && sources.all (fun s =>
        localDeps.any (fun d => d.toString.startsWith (s.toString ++ "._native.decide."))) do
      throwError "unexpected template dependencies in {name} {localDeps}"
    logInfo m!"{name} covers all five templates"

end M0.ConfigChecks
