import M0
import MachCSL.Binary.Embed

/-! Optional regression on three real QEMU device trees and one ELF.
See docs/m0.md for the dump commands. The tests check the reset PMA, boot
through the FDT constructor, and exercise later local code paths. -/
namespace M0.ConfigChecks
open MachCSL M0.Regions.Normalize

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def elf : File := binary_file% ".lake/m0/m0.elf"
def image := elf.load.get (by decide +kernel)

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

def two := input 2 64 dt2 0x83e00000 (by decide +kernel) (by decide) (by constructor <;> decide +kernel)
def four := input 4 128 dt4 0x87e00000 (by decide +kernel) (by decide) (by constructor <;> decide +kernel)
def eight := input 8 256 dt8 0x8fe00000 (by decide +kernel) (by decide) (by constructor <;> decide +kernel)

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

theorem boot2 : BootCheck supported2 two := boot supported2 two small.placement
theorem boot4 : BootCheck supported4 four := boot supported4 four middle.placement
theorem boot8 : BootCheck supported8 eight := boot supported8 eight big.placement

/-- Check the ELF bytes once. Each target board reuses this certificate. -/
theorem linked : Runtime.Parser image := by
  constructor
  · constructor
    · constructor <;> decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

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
    i.bootToTree (GF := GF) k a image

theorem execute [Reset.StubWindow] (h : i.Stub k a) (fits : image.fits i.config = true) :
    Execution i k a := by
  intro hlc GF gs ctx
  have hc : Runtime.Parser image := linked.onBoard
  exact ⟨i.witness k a h image hc.toAssembly fits, i.consoleWitness k a h image hc.toConsole fits,
    i.treeWitness k a h image hc fits⟩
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
end

section
local instance : Board := ⟨board 4 128, supported4⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl
theorem run4 : Execution four ⟨3, by decide⟩ stub4 :=
  execute _ _ _ (by constructor <;> decide +kernel) middle.placement
end

section
local instance : Board := ⟨board 8 256, supported8⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl
theorem run8 : Execution eight ⟨7, by decide⟩ stub8 :=
  execute _ _ _ (by constructor <;> decide +kernel) big.placement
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
end

end M0.ConfigChecks
