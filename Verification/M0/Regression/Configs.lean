import Verification.M0.Regression.Board
import M0
import M0.Certificates.Generation.Proposals
import M0.Certificates.Checks.Discovery
import Verification.M0.Image
import Verification.M0.Fixtures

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

open M0.Artifact (elf image)

abbrev board := Regression.machineAt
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
  supported := ⟨valid, by simp [Runtime.Resources.config,resources,board,Regression.machineAt],⟨Nat.le_refl _,Nat.le_refl _⟩⟩

def one := input 1 128 dt1 0x87e00000 (by decide +kernel) (by decide) (by constructor <;> decide +kernel)
def two := input 2 64 dt2 0x83e00000 (by decide +kernel) (by decide) (by constructor <;> decide +kernel)
def four := input 4 128 dt4 0x87e00000 (by decide +kernel) (by decide) (by constructor <;> decide +kernel)
def eight := input 8 256 dt8 0x8fe00000 (by decide +kernel) (by decide) (by constructor <;> decide +kernel)

theorem supported1 : (board 1 128).SailCompatible := by compatible_board

theorem supported2 : (board 2 64).SailCompatible := by compatible_board

theorem supported4 : (board 4 128).SailCompatible := by compatible_board

theorem supported8 : (board 8 256).SailCompatible := by compatible_board

structure Checks (b : BootConfig) (pages : Nat) : Prop where
  same : File.loadFor elf b = some image
  placement : image.fits b = true
  layout : (layoutFor b).Valid
  capacity : Runtime.room b
  metadata : FrameMeta.pageCount b.ram = pages
  merge : Merge.MergeOK b
  select : Runtime.Geometry.Selection.SelectOK (layoutFor b)
  scan : FrameMeta.ScanOK b (layoutFor b).regions

theorem Checks.ofLayout {b : BootConfig} {pages : Nat}
    (loaded : File.loadFor elf b = some image) (fits : image.fits b = true)
    (size : FrameMeta.pageCount b.ram = pages) (v : b.Valid) (pos : 0 < b.ram.base)
    (h : Runtime.Geometry.Suitable b) : Checks b pages :=
  ⟨loaded,fits,h.layout v pos,h.room v,size,h.mergeOK v pos,h.selectOK v pos,h.scanOK v pos⟩

local macro "check_config" : tactic =>
  `(tactic| exact Checks.ofLayout (by kernel_rfl) (by decide +kernel) (by decide +kernel)
    (by constructor <;> decide +kernel) (by decide) (by decide +kernel))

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

/-- Exercise nonzero boot IDs as well as three different DTB pointers.
These instructions belong to the test firmware, outside the ELF. -/
def stub2 : Reset.Args := regression_stub 1 0x3e00
def stub4 : Reset.Args := regression_stub 3 0x7e00
def stub8 : Reset.Args := regression_stub 7 0xfe00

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
  have hc : Runtime.FindCode image := Artifact.linked.onBoard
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
  exact i.bootFormat k a h Artifact.code.onBoard fits check
end

/-- Keep all bytes except the values of /cpus/timebase-frequency and
/chosen/rng-seed. These offsets are specific to the QEMU dumps. The
proof checks that the program really runs with both holes. -/
def slices (dt : File) (cpus : Nat) : Runtime.View.Pieces :=
  let seed := 1036 + 432 * cpus
  [ ⟨0,620⟩, ⟨624,seed-624⟩, ⟨seed+32,dt.size-(seed+32)⟩ ]

/-- Independent expectations for the linked image. All projections of
one survey share the same block and PC counts. -/
structure Measurement where
  beforeAllocator : Nat
  probe : Nat
  call : Nat
  blocks : Nat
  pcs : Nat

namespace Expected
-- All five fixtures follow the same allocator and logger path. Keep
-- this expectation independent of the implementation of Selection.toCpus.
def toCpus : Nat := 59
def hart1 : Measurement := ⟨58821, 9126, 64356, 64421, 4432⟩
def hart2 : Measurement := ⟨70861, 15491, 79095, 80245, 4598⟩
def sparse : Measurement := ⟨90113, 23393, 102578, 104266, 4603⟩
def hart4 : Measurement := ⟨94941, 28221, 108573, 110799, 4598⟩
def hart8 : Measurement := ⟨143101, 53681, 167529, 171907, 4598⟩
end Expected

/-- All projections use the single measured prefix. The kernel checks the
address bound and the exact length of the remaining metadata code.
The source board is explicit so projections also work on a different board. -/
structure Sample (platform : Board) {dt : File} {pa : PAddr}
    (i : Runtime.Input platform.hw dt pa 0x200000) (nodes call blocks count : Nat) : Prop where
  prefixCheck : i.callTemplate (platform := platform) (slices dt nodes) image 200000 = some call
  template : i.template (platform := platform) (slices dt nodes) image 200000 = some (blocks,count)
  uniform : i.uniform (platform := platform) image 200000 = some (blocks,count)

theorem Sample.ofSurvey [platform : Board] {dt : File} {pa : PAddr}
    {i : Runtime.Input machine dt pa 0x200000} {nodes call count : Nat}
    (survey : i.surveyTemplate (slices dt nodes) image 200000 = some (call,count))
    (h : Runtime.Geometry.Suitable i.config) (mapped : pa.toNat + 40 ≤ 2^39)
    (enough : call + Runtime.Metadata.suffixBlocks i.config ≤ 200000) :
    Sample platform i nodes call (call + Runtime.Metadata.suffixBlocks i.config) count := by
  have t := i.survey_format h mapped survey enough
  exact ⟨i.survey_call survey,t,i.template_sound t⟩

section
local instance : Board := ⟨board 1 128, supported1⟩
regression_window
theorem args1 : one.Stub ⟨0, by decide⟩ Reset.reference := by constructor <;> decide +kernel
theorem survey1 : one.surveyTemplate (slices dt1 1) image 200000 =
    some (Expected.hart1.call,Expected.hart1.pcs) := by decide +native
theorem sample1 : Sample inferInstance one 1 Expected.hart1.call Expected.hart1.blocks Expected.hart1.pcs :=
  Sample.ofSurvey survey1 (by decide +kernel) (by decide) (by decide +kernel)
theorem checked1 : one.checkBoot ⟨0, by decide⟩ image 200000 = some (Expected.hart1.blocks, Expected.hart1.pcs) :=
  one.uniform_sound _ sample1.uniform
theorem format1 : ThroughFormat one ⟨0, by decide⟩ Reset.reference Expected.hart1.blocks Expected.hart1.pcs :=
  verify _ _ _ args1 (by decide +kernel) checked1
end

section
local instance : Board := ⟨board 2 64, supported2⟩
regression_window
theorem args2 : two.Stub ⟨1, by decide⟩ stub2 := by constructor <;> decide +kernel
theorem run2 : Execution two ⟨1, by decide⟩ stub2 :=
  execute _ _ _ args2 small.placement
theorem survey2 : two.surveyTemplate (slices dt2 2) image 200000 =
    some (Expected.hart2.call,Expected.hart2.pcs) := by decide +native
theorem sample2 : Sample inferInstance two 2 Expected.hart2.call Expected.hart2.blocks Expected.hart2.pcs :=
  Sample.ofSurvey survey2 (by decide +kernel) (by decide) (by decide +kernel)
theorem checked2 : two.checkBoot ⟨1, by decide⟩ image 200000 = some (Expected.hart2.blocks, Expected.hart2.pcs) :=
  two.uniform_sound _ sample2.uniform
theorem format2 : ThroughFormat two ⟨1, by decide⟩ stub2 Expected.hart2.blocks Expected.hart2.pcs :=
  verify _ _ _ args2 small.placement checked2

/-- Start from the files and the encoded firmware arguments alone.
Reuse checked2 after reducing only the input contract in the kernel. -/
theorem raw2 : Runtime.checkStub image dt2 0x200000 stub2 200000 = some (Expected.hart2.blocks,Expected.hart2.pcs) := by
  rw [two.checkStub_eq ⟨1, by decide⟩ stub2 args2 small.placement 200000]
  exact checked2

theorem fromFiles {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
    ∃ s : Runtime.Selection machine dt2 stub2.blob 0x200000 stub2.hid.toNat,
      s.input.bootTo s.index stub2 image (s.input.formatPoint (GF := GF) s.index image Expected.hart2.blocks) ∧
      s.input.Result s.index image Expected.hart2.blocks Expected.hart2.pcs :=
  Runtime.fromStub Artifact.code.onBoard raw2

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

theorem supported3 : (board 5 96).SailCompatible := by compatible_board
local instance : Board := ⟨board 5 96, supported3⟩
regression_window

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

def stub3 : Reset.Args := regression_stub 2 0x5e00

theorem survey3 : three.surveyTemplate (slices sparse 4) image 200000 =
    some (Expected.sparse.call,Expected.sparse.pcs) := by decide +native
theorem sample3 : Sample inferInstance three 4 Expected.sparse.call Expected.sparse.blocks Expected.sparse.pcs :=
  Sample.ofSurvey survey3 (by decide +kernel) (by decide) (by decide +kernel)
theorem checked3 : Runtime.checkDevice image sparse 0x85e00000 0x200000 2 200000 =
    some (Expected.sparse.blocks,Expected.sparse.pcs) := by
  let k : Fin three.config.harts := ⟨1, by decide⟩
  change Runtime.checkDevice image sparse 0x85e00000 0x200000 (three.hart k).val 200000 = _
  rw [three.checkDevice_eq k (img := image) (by decide +kernel) (by decide) (by decide)]
  exact three.uniform_sound k sample3.uniform

theorem supervisor3 {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
    ∃ s : Runtime.Selection machine sparse 0x85e00000 0x200000 2,
      s.input.supervisorTo s.index image (s.input.formatPoint (GF := GF) s.index image Expected.sparse.blocks) ∧
      s.input.Result s.index image Expected.sparse.blocks Expected.sparse.pcs :=
  Runtime.fromDevice Artifact.code.onBoard checked3

theorem format3 {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
    ∃ s : Runtime.Selection machine sparse stub3.blob 0x200000 stub3.hid.toNat,
      s.input.bootTo s.index stub3 image (s.input.formatPoint (GF := GF) s.index image Expected.sparse.blocks) ∧
      s.input.Result s.index image Expected.sparse.blocks Expected.sparse.pcs := by
  refine Runtime.fromStub (budget := 200000) Artifact.code.onBoard ?_
  unfold Runtime.checkStub
  rw [ite_eq_left (by decide +kernel)]
  exact checked3

example : Runtime.checkDevice image sparse 0x85e00000 0x200000 1 200000 = none := by kernel_rfl
end

section
local instance : Board := ⟨board 4 128, supported4⟩
regression_window
theorem run4 : Execution four ⟨3, by decide⟩ stub4 :=
  execute _ _ _ (by constructor <;> decide +kernel) middle.placement
theorem survey4 : four.surveyTemplate (slices dt4 4) image 200000 =
    some (Expected.hart4.call,Expected.hart4.pcs) := by decide +native
theorem sample4 : Sample inferInstance four 4 Expected.hart4.call Expected.hart4.blocks Expected.hart4.pcs :=
  Sample.ofSurvey survey4 (by decide +kernel) (by decide) (by decide +kernel)
theorem checked4 : four.checkBoot ⟨3, by decide⟩ image 200000 = some (Expected.hart4.blocks, Expected.hart4.pcs) :=
  four.uniform_sound _ sample4.uniform
theorem format4 : ThroughFormat four ⟨3, by decide⟩ stub4 Expected.hart4.blocks Expected.hart4.pcs :=
  verify _ _ _ (by constructor <;> decide +kernel) middle.placement checked4
end

section
local instance : Board := ⟨board 8 256, supported8⟩
regression_window
theorem run8 : Execution eight ⟨7, by decide⟩ stub8 :=
  execute _ _ _ (by constructor <;> decide +kernel) big.placement
theorem survey8 : eight.surveyTemplate (slices dt8 8) image 200000 =
    some (Expected.hart8.call,Expected.hart8.pcs) := by decide +native
theorem sample8 : Sample inferInstance eight 8 Expected.hart8.call Expected.hart8.blocks Expected.hart8.pcs :=
  Sample.ofSurvey survey8 (by decide +kernel) (by decide) (by decide +kernel)
theorem checked8 : eight.checkBoot ⟨7, by decide⟩ image 200000 = some (Expected.hart8.blocks, Expected.hart8.pcs) :=
  eight.uniform_sound _ sample8.uniform
theorem format8 : ThroughFormat eight ⟨7, by decide⟩ stub8 Expected.hart8.blocks Expected.hart8.pcs :=
  verify _ _ _ (by constructor <;> decide +kernel) big.placement checked8
end

section
/-- Increase the hardware capacity while keeping the exact same DTB,
ELF, firmware and boot hart as run2. -/
def expanded := board 32 (512 * 1024)
regression_board expanded

def limited := two.expand expanded (by decide) ⟨by decide, by decide⟩
theorem runExpanded : Execution limited ⟨1, by decide⟩ stub2 :=
  execute _ _ _ (args2.expand expanded (by decide) ⟨by decide, by decide⟩) small.placement

/-- Changing only the hardware limits needs no new native search. -/
theorem formatExpanded : ThroughFormat limited ⟨1, by decide⟩ stub2 Expected.hart2.blocks Expected.hart2.pcs :=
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
  | qemu1 : Fixture dt1 0x87e00000 Expected.hart1.blocks Expected.hart1.pcs
  | qemu2 : Fixture dt2 0x83e00000 Expected.hart2.blocks Expected.hart2.pcs
  | varied : Fixture sparse 0x85e00000 Expected.sparse.blocks Expected.sparse.pcs
  | qemu4 : Fixture dt4 0x87e00000 Expected.hart4.blocks Expected.hart4.pcs
  | qemu8 : Fixture dt8 0x8fe00000 Expected.hart8.blocks Expected.hart8.pcs

section
variable [platform : Board] {dt : File} {pa : PAddr} {fw n count : Nat}
    (f : Fixture dt pa n count) (i : Runtime.Input machine dt pa fw) (k : Fin i.config.harts)
include f

theorem allHarts (budget : Nat) :
    i.checkBoot k image budget = if n ≤ budget then some (n,count) else none := by
  apply i.uniform_exact k (budget := 200000)
  cases f with
  | qemu1 => exact (i.uniform_onBoard (other := ⟨_,supported1⟩) one _ _).trans sample1.uniform
  | qemu2 => exact (i.uniform_onBoard (other := ⟨_,supported2⟩) two _ _).trans sample2.uniform
  | varied => exact (i.uniform_onBoard (other := ⟨_,supported3⟩) three _ _).trans sample3.uniform
  | qemu4 => exact (i.uniform_onBoard (other := ⟨_,supported4⟩) four _ _).trans sample4.uniform
  | qemu8 => exact (i.uniform_onBoard (other := ⟨_,supported8⟩) eight _ _).trans sample8.uniform

variable [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx]

theorem bootAny (a : Reset.Args) (args : i.Stub k a) (fits : image.fits i.config = true) :
    i.bootTo k a image (i.formatPoint (GF := GF) k image n) ∧ i.Result k image n count :=
  i.bootFormat k a args Artifact.code.onBoard fits
    ((allHarts f i k n).trans (ite_eq_left (Nat.le_refl n)))

theorem supervisorAny (fits : image.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) :
    i.supervisorTo k image (i.formatPoint (GF := GF) k image n) ∧ i.Result k image n count :=
  i.supervisorFormat k Artifact.code.onBoard fits reserved mapped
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
  | from1 {cfg} : Matches dt1 one.config 1 dt cfg → Family dt cfg 0x87e00000 Expected.hart1.blocks Expected.hart1.pcs
  | from2 {cfg} : Matches dt2 two.config 2 dt cfg → Family dt cfg 0x83e00000 Expected.hart2.blocks Expected.hart2.pcs
  | from3 {cfg} : Matches sparse three.config 4 dt cfg → Family dt cfg 0x85e00000 Expected.sparse.blocks Expected.sparse.pcs
  | from4 {cfg} : Matches dt4 four.config 4 dt cfg → Family dt cfg 0x87e00000 Expected.hart4.blocks Expected.hart4.pcs
  | from8 {cfg} : Matches dt8 eight.config 8 dt cfg → Family dt cfg 0x8fe00000 Expected.hart8.blocks Expected.hart8.pcs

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
      (xs := slices dt1 1) one i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ sample1.template
  | from2 h =>
    exact Runtime.Input.fromTemplate (platform := ⟨_,supported2⟩) (other := platform)
      (xs := slices dt2 2) two i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ sample2.template
  | from3 h =>
    exact Runtime.Input.fromTemplate (platform := ⟨_,supported3⟩) (other := platform)
      (xs := slices sparse 4) three i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ sample3.template
  | from4 h =>
    exact Runtime.Input.fromTemplate (platform := ⟨_,supported4⟩) (other := platform)
      (xs := slices dt4 4) four i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ sample4.template
  | from8 h =>
    exact Runtime.Input.fromTemplate (platform := ⟨_,supported8⟩) (other := platform)
      (xs := slices dt8 8) eight i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ sample8.template

theorem matchingPrefix :
    Runtime.Geometry.Suitable i.config ∧
    ∃ m, n = m + Runtime.Metadata.suffixBlocks i.config ∧
      Runtime.Metadata.AtCall i.config (i.commonStart image) m := by
  cases f with
  | from1 h =>
    exact Runtime.Input.familyCall (platform := ⟨_,supported1⟩) (other := platform)
      (xs := slices dt1 1) one i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ sample1.prefixCheck
      (by decide +kernel) (by decide +kernel)
  | from2 h =>
    exact Runtime.Input.familyCall (platform := ⟨_,supported2⟩) (other := platform)
      (xs := slices dt2 2) two i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ sample2.prefixCheck
      (by decide +kernel) (by decide +kernel)
  | from3 h =>
    exact Runtime.Input.familyCall (platform := ⟨_,supported3⟩) (other := platform)
      (xs := slices sparse 4) three i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ sample3.prefixCheck
      (by decide +kernel) (by decide +kernel)
  | from4 h =>
    exact Runtime.Input.familyCall (platform := ⟨_,supported4⟩) (other := platform)
      (xs := slices dt4 4) four i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ sample4.prefixCheck
      (by decide +kernel) (by decide +kernel)
  | from8 h =>
    exact Runtime.Input.familyCall (platform := ⟨_,supported8⟩) (other := platform)
      (xs := slices dt8 8) eight i ⟨h.size,h.ram,h.harts,h.header,h.bytes⟩ sample8.prefixCheck
      (by decide +kernel) (by decide +kernel)

theorem matchingCopies (mapped : pa.toNat + 40 ≤ 2^39) :
    ∃ m, n = m + Runtime.Metadata.suffixBlocks i.config ∧ i.CopiesFrom k image m := by
  obtain ⟨h,m,eq,exec⟩ := matchingPrefix i f
  exact ⟨m,eq,(i.fromCall k h mapped exec).2⟩

theorem matchingFormat [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (a : Reset.Args) (args : i.Stub k a)
    (fits : image.fits i.config = true) :
    i.bootTo k a image (i.formatPoint (GF := GF) k image n) ∧ i.Result k image n count :=
  i.bootFormat k a args Artifact.code.onBoard fits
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
    ∃ steps, i.formatAt (GF := GF) k image (n+steps) (i.bootTo k a image)

theorem proveRoute {n : Nat} {q : Route} (fits : image.fits i.config = true)
    (h : Runtime.Geometry.Suitable i.config)
    (pref : i.untilAllocator image 200000 = some n)
    (valid : q.valid image dt i.config.harts = true) :
    FromCount i (n+Runtime.Geometry.Selection.toCpus i.config) := by
  intro k a args hlc GF gs ctx
  have ok := i.geometryFits h Artifact.code.onBoard.tailLayout fits
  have ready := i.reachFromAllocator h ok pref
  obtain ⟨steps,call⟩ := i.callFromCpus h ok args.mapped ready valid
  exact ⟨steps,i.bootFromCall k a args Artifact.code.onBoard fits h call⟩
end

/-- Check the two intermediate counts as well as the final launch.
The probe, post-region and boot theorems all use the same prefix. -/
structure Checkpoints [platform : Board] [Reset.StubWindow] {dt : File} {pa : PAddr}
    (i : Runtime.Input machine dt pa 0x200000) (regions probe after total : Nat) : Prop where
  isa : i.ISAProbe image regions probe
  selected : i.AfterRegions image regions after
  format : FromCount i total

theorem checkpoints [platform : Board] [Reset.StubWindow] {dt : File} {pa : PAddr}
    (i : Runtime.Input machine dt pa 0x200000) {regions probe : Nat} {q : Route}
    (fits : image.fits i.config = true) (h : Runtime.Geometry.Suitable i.config)
    (tail : i.tailOK image = true) (runs : i.untilAllocator image 200000 = some (regions+probe))
    (valid : q.valid image dt i.config.harts = true) :
    Checkpoints i regions probe (probe + Runtime.Geometry.Selection.toCpus i.config)
      (regions+probe + Runtime.Geometry.Selection.toCpus i.config) := by
  have done := i.probeOfPrefix (n := regions) h runs
  exact ⟨done,i.afterRegionsOfProbe h tail done,proveRoute i fits h runs valid⟩

section
local instance : Board := ⟨board 1 128, supported1⟩
regression_window

theorem route1 : plan1.valid image dt1 1 = true := by check_children
theorem before1 : one.untilAllocator image 200000 = some Expected.hart1.beforeAllocator := by decide +native
theorem results1 : Checkpoints one
    (Runtime.Input.regionBlocks dt1 10675 Runtime.Reloc.Pattern.Discovery.count 23654 5338)
      Expected.hart1.probe (Expected.hart1.probe + Expected.toCpus)
      (Expected.hart1.beforeAllocator + Expected.toCpus) :=
  by
    apply checkpoints one (q := plan1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact before1
    · exact route1
end

section
local instance : Board := ⟨board 2 64, supported2⟩
regression_window

theorem route2 : plan2.valid image dt2 2 = true := by check_children
theorem before2 : two.untilAllocator image 200000 = some Expected.hart2.beforeAllocator := by decide +native
theorem results2 : Checkpoints two
    (Runtime.Input.regionBlocks dt2 12945 Runtime.Reloc.Pattern.Discovery.count 25924 6473)
      Expected.hart2.probe (Expected.hart2.probe + Expected.toCpus)
      (Expected.hart2.beforeAllocator + Expected.toCpus) :=
  by
    apply checkpoints two (q := plan2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact before2
    · exact route2
end

section
local instance : Board := ⟨board 5 96, supported3⟩
regression_window

theorem route3 : plan3.valid image sparse 3 = true := by check_children
theorem before3 : three.untilAllocator image 200000 = some Expected.sparse.beforeAllocator := by decide +native
theorem results3 : Checkpoints three
    (Runtime.Input.regionBlocks sparse 17485 Runtime.Reloc.Pattern.Discovery.count 30464 8743)
      Expected.sparse.probe (Expected.sparse.probe + Expected.toCpus)
      (Expected.sparse.beforeAllocator + Expected.toCpus) :=
  by
    apply checkpoints three (q := plan3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact before3
    · exact route3
end

section
local instance : Board := ⟨board 4 128, supported4⟩
regression_window

theorem route4 : plan4.valid image dt4 4 = true := by check_children
theorem before4 : four.untilAllocator image 200000 = some Expected.hart4.beforeAllocator := by decide +native
theorem results4 : Checkpoints four
    (Runtime.Input.regionBlocks dt4 17485 Runtime.Reloc.Pattern.Discovery.count 30464 8743)
      Expected.hart4.probe (Expected.hart4.probe + Expected.toCpus)
      (Expected.hart4.beforeAllocator + Expected.toCpus) :=
  by
    apply checkpoints four (q := plan4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact before4
    · exact route4
end

section
local instance : Board := ⟨board 8 256, supported8⟩
regression_window

theorem route8 : plan8.valid image dt8 8 = true := by check_children
theorem before8 : eight.untilAllocator image 200000 = some Expected.hart8.beforeAllocator := by decide +native
theorem results8 : Checkpoints eight
    (Runtime.Input.regionBlocks dt8 26565 Runtime.Reloc.Pattern.Discovery.count 39544 13283)
      Expected.hart8.probe (Expected.hart8.probe + Expected.toCpus)
      (Expected.hart8.beforeAllocator + Expected.toCpus) :=
  by
    apply checkpoints eight (q := plan8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact before8
    · exact route8
end

end Children

open Lean in
run_cmd do
  for (name, source) in [(``format1, ``survey1), (``format2, ``survey2), (``format3, ``survey3),
      (``format4, ``survey4), (``format8, ``survey8), (``formatExpanded, ``survey2),
      (``fromFiles, ``survey2), (``supervisor3, ``survey3),
      (``Children.results1, ``Children.before1),
      (``Children.results2, ``Children.before2),
      (``Children.results3, ``Children.before3),
      (``Children.results4, ``Children.before4),
      (``Children.results8, ``Children.before8)] do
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
