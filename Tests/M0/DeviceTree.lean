import M0.DeviceTree.ChosenBoot
import M0.DeviceTree.CPU.Boot
import M0.Certificates.Family.Settings
import M0.Certificates.Family.Census
import M0.Safety.Placement
import M0.Runtime.Metadata.DescriptorPath

/-! Small synthetic device trees for testing without QEMU or the OSTD ELF. -/
namespace Tests.DeviceTree
open MachCSL M0 M0.Runtime

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private def word (n : Nat) := [n >>> 24, n >>> 16, n >>> 8, n].map (· % 256)
private def str (s : String) := Fdt.ascii s ++ [0]
private def pad (xs : List Nat) := xs ++ List.replicate ((4 - xs.length % 4) % 4) 0

private def keys := ["#address-cells","#size-cells","reg","device_type","status","mmu-type"]

private def prop (name : String) (xs : List Nat) :=
  let off := ((keys.takeWhile (· != name)).flatMap str).length
  word 3 ++ word xs.length ++ word off ++ pad xs

private def node (name : String) (xs : List Nat) := word 1 ++ pad (str name) ++ xs ++ word 2

private def cpu (name : String) (id : Nat) (status mmu : String) (wide : Bool := false) :=
  let reg := if wide then word (id >>> 32) ++ word id else word id
  node name (prop "reg" reg ++ prop "device_type" (str "cpu") ++
    prop "status" (str status) ++ prop "mmu-type" (str mmu) ++ node "interrupt-controller" [])

private def fixture (last : Nat) (bytes : Nat := 0x4000000) (padding : Nat := 0)
    (declared : Option Nat := none) (slots : Option Nat := none) (wide : Bool := false) : M0.File :=
  let ns := keys.flatMap str
  let children := match slots with
    | some n => (List.range n).flatMap fun id => cpu s!"cpu@{id}" id "okay" "riscv,sv48" wide
    | none =>
      cpu "cpu@2" 2 "okay" "riscv,sv48" wide ++ cpu "cpu@3" 3 "disabled" "riscv,sv48" wide ++
      cpu "cpu@4" 4 "okay" "riscv,none" wide ++ cpu "cpu@f" last "ok" "riscv,sv39" wide
  let cpus := node "cpus" (prop "#address-cells" (word (if wide then 2 else 1)) ++
    prop "#size-cells" (word 0) ++ children)
  let ram := node "memory@80000000" (prop "reg" ([0,0x80000000,bytes >>> 32,bytes].flatMap word))
  let body := node "" (prop "#address-cells" (word 2) ++ prop "#size-cells" (word 2) ++
    word 4 ++ cpus ++ ram) ++ word 9
  let start := 56 + padding
  let size := start + body.length + ns.length
  let header := [0xd00dfeed, size, start, start + body.length, 40, 17, 16, 2, ns.length,
    declared.getD body.length].flatMap word
  let bytes := header ++ List.replicate (16 + padding) 0 ++ body ++ ns
  -- This fixture occupies one little-endian File chunk.
  ⟨bytes.length, [bytes.reverse.foldl (fun w b => (w <<< 8) + b) 0]⟩

-- Missing root counts default independently. A short, zero or unsupported
-- explicit count must never silently select a default.
private def rootWidths (key : String) (off len : Nat) :=
  Fdt.widths (MachCSL.Binary.File.pack ⟨#[0,0,0,1, 0,0,0,2, 0,0,0,0, 0,0,0,3]⟩)
    ⟨[],[(Fdt.ascii key,⟨off,len⟩)]⟩

example : rootWidths "#address-cells" 0 4 = some ⟨.one,.one⟩ ∧
    rootWidths "#size-cells" 4 4 = some ⟨.two,.two⟩ ∧
    rootWidths "#address-cells" 0 3 = none ∧ rootWidths "#size-cells" 8 4 = none ∧
    rootWidths "#address-cells" 12 4 = none := by decide +kernel

private def board : MachineConfig := ⟨16,⟨0x80000000,0x4000000⟩⟩
private def sample := fixture 15

-- CPU enumeration is independent of the split at 4 GiB.
example : Reloc.hartCountOK sample 2 = true := by kernel_rfl
example : Reloc.hartCountOK sample 4 = false := by kernel_rfl
example : Reloc.hartCountOK (fixture 15 0x7ffff000) 2 = true := by kernel_rfl
example : Reloc.hartCountOK (fixture 15 0x80000000) 2 = true := by kernel_rfl
example : Reloc.hartCountOK (fixture 15 0x200000000) 2 = true := by kernel_rfl
example : Reloc.Child.Route.flags sample = some [true,false,false,true] := by kernel_rfl

section Family
open Reloc.Family

-- This fixture puts sparse CPUs before the RAM node, unlike the virt template.
private theorem original : Runtime.discover sample =
    some ⟨⟨0x80000000,0x4000000⟩,[2,15]⟩ := by kernel_rfl

example (ram : RamBank) (base : ram.base < 2^64) (size : ram.size < 2^64) :
    Runtime.discover (withBank sample ram) = some ⟨ram,[2,15]⟩ :=
  discover_withBank (by decide +kernel) (by decide +kernel)
    (by unfold Edit.packed; decide +kernel) (by kernel_rfl) (by kernel_rfl) original base size

example : sameLayout sample (withBank sample ⟨0x100000000,0x180000000⟩) = true := by kernel_rfl
example : sameLayout sample (Edit.put sample 0 0) = false := by kernel_rfl
example : sameLayout sample (fixture 3) = false := by kernel_rfl
example : sameLayout sample {sample with size := sample.size-1} = false := by kernel_rfl

-- CPU properties are located by parsing the tree, including a sparse ID.
private def slot := (Slot.find sample 0).get (by decide +kernel)
private theorem clearCPU : parserClear (scanMask sample) sample = true := by kernel_rfl
example (id : BitVec 32) : withId sample 0 id = some (slot.setId id) := slot.withId_eq id
example (id : BitVec 32) :
    ((cpuNode (slot.setId id) 0).bind (Fdt.regId (slot.setId id))) = some id.toNat :=
  slot.cell id clearCPU
example (id : BitVec 32) : Fdt.word (slot.setId id) slot.field.off = id.toNat := slot.read id
example (id : BitVec 32) : Agreement (probeMask sample) sample (slot.setId id) :=
  slot.changed id false

private def wideTree := fixture 15 (wide := true)
private def wideSlot := (Slot.find wideTree 3).get (by decide +kernel)
example (id : BitVec 32) :
    ((cpuNode (wideSlot.setId id) 3).bind (Fdt.regId (wideSlot.setId id))) = some id.toNat :=
  wideSlot.cell id (by kernel_rfl)
example : (withId wideTree 3 0xffffffff).bind Runtime.discover =
    some ⟨⟨0x80000000,0x4000000⟩,[2,0xffffffff]⟩ := by kernel_rfl
example : (withId (fixture (2^32) (wide := true)) 3 1).isNone := by kernel_rfl

private def lastSlot := (Slot.find sample 3).get (by decide +kernel)
private def values (a b : BitVec 32) : List (Setting sample) :=
  [(slot.regField,a),(lastSlot.regField,b)]

private theorem separate (a b : BitVec 32) : Setting.Disjoint (values a b) := by
  simp only [Setting.Disjoint,values,List.pairwise_cons,List.forall_mem_cons]
  decide +kernel

example (a b : BitVec 32) (ram : RamBank) (base : ram.base < 2^64) (cap : ram.size < 2^64) :
    let dt := Setting.applyAll ram (values a b)
    Fdt.parse dt = Fdt.parse sample ∧
    Fdt.word dt slot.field.off = a.toNat ∧ Fdt.word dt lastSlot.field.off = b.toNat ∧
    Fdt.be dt (bank sample).start 8 = ram.base ∧
    Fdt.be dt ((bank sample).start + 8) 8 = ram.size := by
  have clear := separate a b
  exact ⟨(Setting.agreement ram (values a b) (by decide +kernel) (by decide +kernel) true).parse clearCPU,
    Setting.read ram _ slot.packed clear (slot.regField,a) (.head _),
    Setting.read ram _ slot.packed clear (lastSlot.regField,b) (.tail _ (.head _)),
    Setting.readBank ram _ slot.packed (by decide +kernel) clear base cap⟩

example : ¬Setting.Disjoint [(slot.regField,1),(slot.regField,2)] := by decide +kernel
example : timebaseField sample = none := by kernel_rfl

private def moved := (withId sample 0 7).get (by decide +kernel)
private def failed := (withStatus sample 0 false).get (by decide +kernel)
example : Runtime.discover moved = some ⟨⟨0x80000000,0x4000000⟩,[7,15]⟩ := by kernel_rfl
example : Runtime.discover failed = some ⟨⟨0x80000000,0x4000000⟩,[15]⟩ := by kernel_rfl
example : agrees (scanMask sample) sample moved = true := by kernel_rfl
example : agrees (probeMask sample) sample moved = true := by kernel_rfl
example : agrees (scanMask sample) sample failed = true := by kernel_rfl
example : agrees (probeMask sample) sample failed = false := by kernel_rfl
example : agrees (scanMask sample) sample (Edit.put sample 0 0) = false := by kernel_rfl
example : withId sample 4 8 = none := by kernel_rfl
-- The old "disabled" string has a different width. Never overwrite the next token.
example : withStatus sample 1 true = none := by kernel_rfl

-- An eight-byte field can straddle the packed file's 4 KiB boundary.
private def crossing := Edit.write ⟨4102,[0,0]⟩ 4092 8 0x1122334455667788
example : Fdt.be crossing 4092 8 = 0x1122334455667788 := by kernel_rfl
example : crossing.byte 4091 = 0 ∧ crossing.byte 4100 = 0 := by decide +kernel
end Family

section Census
open Reloc.Family Reloc.Feature

private def triple := fixture 0 (slots := some 3) (wide := true)
private def tree := (Fdt.parse triple).get (by decide +kernel)

-- Only the status positions are used by the resource decoder.
private def rows : List Reloc.Feature.Round := tree.children.map fun n =>
  ⟨Census.position n, [], [], start, [], start⟩

private theorem ordered : Slots triple rows := by decide +kernel
private theorem packedTriple : Edit.packed triple := by unfold Edit.packed; decide +kernel

example (on : Nat → Bool) :
    Runtime.discover (assign on triple rows) =
        some ⟨board.ram,Census.ids triple on tree.children⟩ ∧
      (Census.ids triple on tree.children).length = ((rows.map Round.pos).filter on).length :=
  Census.discover (old := ⟨board.ram,[0,1,2]⟩) on (Agreement.refl _ _)
    packedTriple packedTriple ordered (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)

private def middleOff (pos : Nat) := rows[1]?.any (fun r => r.pos != pos)
example : Runtime.discover (assign middleOff triple rows) = some ⟨board.ram,[0,2]⟩ := by kernel_rfl
example : ¬ Slots triple (rows ++ rows) := by decide +kernel
example : (Plan.mk [] start rows).supports triple (assign (fun _ => false) triple rows) = false :=
  by kernel_rfl
example : (Plan.mk [] start rows).supports triple (assign middleOff triple rows) = true :=
  by kernel_rfl
end Census

example : sample.size ≤ M0.chunkSize := by decide +kernel

/-- Select a physical ID, including the last sparse ID. Reject a disabled
hart, duplicated IDs, a missing slot and a misplaced blob. -/
example : (selectHart board sample 0x83e00000 0x200000 15).map
    (fun s => (s.input.config.harts, s.index.val, (s.input.hart s.index).val)) =
      some (2,1,15) := by decide +kernel

example : (selectHart board sample 0x83e00000 0x200000 3).isNone := by decide +kernel
example : (selectHart board (fixture 2) 0x83e00000 0x200000 2).isNone := by decide +kernel
example : (selectHart {board with harts := 8} sample 0x83e00000 0x200000 2).isNone := by decide +kernel
example : (selectHart board sample 0x84000000 0x200000 15).isNone := by decide +kernel

private def sparse : Input board sample 0x83e00000 0x200000 where
  resources := ⟨board.ram,[2,15]⟩
  decoded := by decide +kernel
  placement := by decide
  distinct := by decide
  present := by
    intro id hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> decide
  supported := ⟨by constructor <;> decide +kernel,by decide,⟨Nat.le_refl _,Nat.le_refl _⟩⟩

example : sparse.config.harts = 2 ∧ (sparse.hart ⟨0,by decide⟩).val = 2 ∧
    (sparse.hart ⟨1,by decide⟩).val = 15 := by decide +kernel

example : ¬Nonempty (Input board (fixture 2) 0x83e00000 0x200000) := by
  rintro ⟨i⟩
  have dup : discover (fixture 2) = some ⟨board.ram,[2,2]⟩ := by decide +kernel
  have hn := i.distinct
  rw [Option.some.inj (i.decoded.symm.trans dup)] at hn
  exact absurd hn (by decide)

example : discover {sample with size := sample.size - 1} = none := by decide +kernel

/-- With a maximal declared length, adding the offset overflows a
32-bit sum. The decoder rejects it and the RV64 check takes the error edge. -/
private def tooLong := fixture 15 (declared := some 0xffffffff)

example : Fdt.header tooLong = none := by decide +kernel

example : bcond .BLTU (Find.size 0x83e00000 tooLong)
    (Mapped.applyWord (· + ·) (Find.length 0x83e00000 tooLong) (Find.start 0x83e00000 tooLong)) =
    true := by decide +kernel

section Startup
open Iris Iris.BI

local instance : Board where
  hw := board
  compatible := ⟨⟨by decide, by decide, ⟨by decide, by decide⟩, by decide⟩,
    by decide, by decide, by decide⟩

local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl

private def first : Fin sparse.config.harts := ⟨0, by decide⟩
private def stub : Reset.Args :=
  ⟨2, 0x3e00, Bare.base 0x00200513 (.addi 10 0 2), Bare.base 0x03e00597 (.auipc 11 0x3e00),
    rfl, rfl, rfl, rfl⟩

private theorem checked : sparse.Stub first stub := by constructor <;> decide +kernel

/-- Logical CPU zero is hardware hart 2. A dense-index substitution or
a stale DTB address must fail even when both firmware words decode. -/
example : ¬sparse.Stub first Reset.reference := fun h => absurd h.id (by decide +kernel)
example : ¬sparse.Stub first ⟨2, 0x7e00, stub.hartRow, Reset.reference.highRow,
    rfl, rfl, rfl, rfl⟩ := fun h => absurd h.address (by decide +kernel)

example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (img : Image) (hc : Runtime.Console img) (fits : img.fits sparse.config = true) :
    sparse.bootToCall (GF := GF) first stub img :=
  sparse.consoleWitness first stub checked img hc fits

example : (BitVec.extractLsb' 0 32 (bootHid (sparse.hart first))).toNat = 2 :=
  sparse.storedId first

example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (img : Image) (hc : Runtime.FindCode img) (fits : img.fits sparse.config = true) :
    sparse.bootToTree (GF := GF) first stub img ∧ sparse.bootToOnce (GF := GF) first stub img ∧
    sparse.bootToChosen (GF := GF) first stub img ∧
    sparse.bootToFind (GF := GF) first stub img :=
  ⟨sparse.treeWitness first stub checked img hc.toParser fits,
    sparse.onceWitness first stub checked img hc.toOnceCode fits,
    sparse.chosenWitness first stub checked img hc.toChosenCode fits,
    sparse.findWitness first stub checked img hc fits⟩

example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (img : Image) (hc : Runtime.Parser img) (fits : img.fits sparse.config = true)
    (firmware : BootImage) :
    let real := sparse.initial img (stub.overlay firmware)
    let r := Input.afterConsole Input.kernelRAM
    Rust.Fdt.headerAt (GF := GF) 0x83e00000 (Dtb.byte sample) ∗
      real.pool (Input.afterTree r 0x83e00000).free ⊢
      Input.fileBytes 0x83e00000 sample ∗
       real.pool (Input.afterBlob r 0x83e00000 sample.size).free :=
  sparse.recoverDtb Input.kernelMemory hc fits (stub.overlay firmware)

end Startup

section Expanded
/-- Keep the 64 MiB DTB and its sparse IDs on hardware with 32 slots
and 512 GiB. This bank crosses the low Sv39 identity-map limit. -/
private def expanded : MachineConfig := ⟨32, ⟨0x80000000, 2^39⟩⟩
local instance : Board where
  hw := expanded
  compatible := ⟨⟨by decide, by decide, ⟨by decide, by decide⟩, by decide⟩,
    by decide, by decide, by decide⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide, by decide⟩
  base := rfl

private def sameInput := sparse.expand expanded (by decide) ⟨by decide, by decide⟩

example : ¬LowRam := fun h => absurd h.below (by decide)
example : sameInput.config = sparse.config := rfl

example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (img : Image) (hc : @Runtime.Console referenceBoard img) (fits : img.fits sparse.config = true) :
    sameInput.bootToCall (GF := GF) first stub img :=
  sameInput.consoleWitness first stub
    (checked.expand expanded (by decide) ⟨by decide, by decide⟩) img hc.onBoard fits

/-- RAM continues past the end of the single Sv48 linear leaf. The
last complete header fits, while moving it one byte further fails. -/
example : Rust.Fdt.Reachable 0x7fffffffd8 := ⟨by decide, by decide⟩
example : inRam 0x7fffffffd9 40 := by decide
example : ¬Rust.Fdt.Reachable 0x7fffffffd9 := fun h => absurd h.mapped (by decide)

example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (img : Image) (hc : @Runtime.FindCode referenceBoard img) (fits : img.fits sparse.config = true) :
    sameInput.bootToTree (GF := GF) first stub img ∧ sameInput.bootToOnce (GF := GF) first stub img ∧
    sameInput.bootToChosen (GF := GF) first stub img ∧
    sameInput.bootToFind (GF := GF) first stub img := by
  have h := checked.expand expanded (by decide) ⟨by decide, by decide⟩
  exact ⟨sameInput.treeWitness first stub h img hc.onBoard.toParser fits,
    sameInput.onceWitness first stub h img hc.onBoard.toOnceCode fits,
    sameInput.chosenWitness first stub h img hc.onBoard.toChosenCode fits,
    sameInput.findWitness first stub h img hc.onBoard fits⟩

example : Early.legal (Rust.linearVA 0x7ffffffff8) 8 expanded.ram = true ∧
    Early.legal (Rust.linearVA 0x8000000000) 8 expanded.ram = false ∧
    Early.legal (Rust.linearVA 0x27fe00000) 8 board.ram = false := by decide +kernel

-- The input advertises 8 GiB and puts the file 2 MiB below the end.
-- A direct supervisor entry can pass the full pointer in a1.
-- Shift the structure block independently of the file's physical address.
private def highTree := fixture 15 0x200000000 24

example : (Find.start 0x27fe00000 highTree).toNat = 80 ∧
    Find.ptr 0x27fe00000 highTree = Rust.linearVA 0x27fe00050 := by decide +kernel

private def large : Input expanded highTree 0x27fe00000 0x200000 where
  resources := ⟨⟨0x80000000, 0x200000000⟩, [2, 15]⟩
  decoded := by decide +kernel
  placement := by decide
  distinct := by decide
  present := by
    intro id hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> decide
  supported := ⟨by constructor <;> decide +kernel, by decide, ⟨by decide, by decide⟩⟩

-- The last page before the DTB is free, but the DTB page is excluded.
example : available large.afterDescriptors.free 0x27fdff000 4096 ∧
    ¬(highCursor large.config).Fits 0x27fe00000 4096 := by
  have v := large.highValid (by decide +kernel) (by decide)
  refine ⟨v.available (by unfold Allocator.Cursor.Fits; decide +kernel),?_⟩
  unfold Allocator.Cursor.Fits
  decide +kernel

-- Moving the same file to the split selects the trailing high interval.
private def nearCut : Input expanded highTree 0x100000000 0x200000 where
  resources := large.resources
  decoded := large.decoded
  placement := by decide
  distinct := large.distinct
  present := large.present
  supported := ⟨by constructor <;> decide +kernel, by decide, ⟨by decide, by decide⟩⟩

example : available nearCut.afterDescriptors.free 0x100001000 4096 ∧
    available nearCut.afterDescriptors.free 0x27ffff000 4096 := by
  have v := nearCut.highValid (by decide +kernel) (by decide)
  constructor <;> apply v.available <;> unfold Allocator.Cursor.Fits <;> decide +kernel

-- A 512 GiB bank needs 8 GiB of descriptors. Leave the DTB on the
-- first high page, then reserve the next 8 GiB in the trailing pool.
private def giant : Input expanded (fixture 15 (2^39)) 0x100000000 0x200000 where
  resources := ⟨expanded.ram,[2,15]⟩
  decoded := by decide +kernel
  placement := by decide
  distinct := large.distinct
  present := large.present
  supported := ⟨by constructor <;> decide +kernel, by decide, ⟨by decide, by decide⟩⟩

example : ¬ lowRoom giant.config ∧ highRoom giant.config ∧
    (selectedCursor giant.config).tail = 0x100001000 ∧
    (remainingHigh giant.config).tail = 0x300001000 := by decide +kernel

example : available giant.afterDescriptors.free 0x300001000 4096 ∧
    available giant.afterDescriptors.free 0xfffff000 4096 ∧
    ¬giant.afterDescriptors.free 0x300000fff := by
  have h : Geometry.Suitable giant.config := by decide +kernel
  refine ⟨(giant.highValid h (by decide)).available ?_, (giant.lowValid h).available ?_,
    (giant.descriptorResidual h).2.2.2 _ ?_ ?_⟩ <;>
    first | (unfold Allocator.Cursor.Fits; decide +kernel) | decide +kernel

example (k j : Nat) (hk : k < 134217728) (hj : j < 8) (store : j ≠ 6) :
    let q := Metadata.Descriptor.cell (selectedCursor giant.config).tail k j
    Early.physical (Allocation.direct q) = q ∧
      Early.legal (Allocation.direct q) 8 giant.config.ram = true :=
  (giant.descriptorAccess (by decide +kernel)).mp (by decide +kernel) k hk j hj store

-- No replay of 134,217,728 loop bodies is needed. The quantified
-- theorem covers the arbitrary original bytes of the entire 8 GiB array.
example {s : Early.State} (pre : Metadata.Descriptor.Resume giant.config s) (xs : Early.Bytes) :
    ∃ k out, 19 ≤ k ∧ k ≤ 22 ∧
      program.run giant.config.ram FrameMeta.resumePC (Metadata.Descriptor.extend giant.config s xs)
        (k + 134217728) = some (Metadata.Descriptor.exitPC,out) ∧
      Metadata.Descriptor.Done giant.config s xs out :=
  giant.descriptorInitRun (by decide +kernel) pre (by decide +kernel) xs

example {s out : Early.State} {xs : Early.Bytes}
    (post : Metadata.Descriptor.Done giant.config s xs out) :
    Report.Word out.mem (Metadata.Descriptor.cell (selectedCursor giant.config).tail 134217727 6) 8
      (Early.read xs (64 * 134217727 + 48) 8) :=
  giant.descriptorWord (by decide +kernel) post
    (k := 134217727) (j := 6) (by decide +kernel) (by decide)

-- The failed 1 TiB request consumes nothing. A 4 GiB request then
-- uses the high suffix and a final page still fits in the low pool.
private def requests := [4096,2^40,2^32,4096]

example :
    let res := (Pools.Cursors.afterMetadata giant.config).run requests
    let low := (descriptorCursor giant.config).tail
    res.1.map Pools.Cursors.Event.address =
      [some low,none,some 0x300001000,some (low + 4096)] ∧
    res.2.low.tail = low + 8192 ∧ res.2.high.tail = 0x400001000 := by decide +kernel

example :
    let res := (Pools.Cursors.afterMetadata giant.config).run requests
    res.1.Pairwise (fun a b => ∀ p, a.covers p → ¬ b.covers p) ∧
      res.2.Valid (Pools.Cursors.residual giant.afterDescriptors res.1) expanded.ram := by
  have pages : ∀ n ∈ requests, Pools.Cursors.Pages n := by
    simp only [requests,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl | rfl | rfl) <;> unfold Pools.Cursors.Pages <;> decide
  have result := (giant.afterValid (by decide +kernel)).run requests pages
  exact ⟨result.2.1.disjoint,result.2.2.1⟩

-- A high DTB is admitted by the supervisor entry. The stub still
-- has to encode its pointer using the two immediate fields.
example (img : Image) (fits : img.fits large.config = true) :
    deviceFits expanded img highTree 0x27fe00000 0x200000 15 2 = true := by
  exact deviceFits_iff.mpr ⟨⟨large,⟨1,by decide⟩,by decide +kernel⟩,fits,
    by decide +kernel,by decide +kernel,rfl⟩

example (a : Reset.Args) : ¬large.Stub ⟨1, by decide⟩ a := by
  intro h
  have low := Input.stubAddress a
  rw [h.address] at low
  exact absurd low (by decide)

example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (img : Image) (hc : @Runtime.FindCode referenceBoard img) (fits : img.fits large.config = true) :
    large.supervisorToTree (GF := GF) ⟨1, by decide⟩ img ∧
    large.supervisorToOnce (GF := GF) ⟨1, by decide⟩ img ∧
    large.supervisorToChosen (GF := GF) ⟨1, by decide⟩ img ∧
    large.supervisorToFind (GF := GF) ⟨1, by decide⟩ img :=
  ⟨large.supervisorWitness _ img hc.onBoard.toParser fits (by decide +kernel) (by decide +kernel),
    large.supervisorOnceWitness _ img hc.onBoard.toOnceCode fits (by decide +kernel) (by decide +kernel),
    large.supervisorChosenWitness _ img hc.onBoard.toChosenCode fits (by decide +kernel) (by decide +kernel),
    large.supervisorFindWitness _ img hc.onBoard fits (by decide +kernel) (by decide +kernel)⟩

end Expanded

section Partial
-- A DTB ending one page below the direct-map boundary leaves room
-- for 64 records in the selected high pool before the first blocked store.
private def wide : MachineConfig := ⟨32,⟨0x80000000,2^41⟩⟩
local instance : Board where
  hw := wide
  compatible := ⟨⟨by decide, by decide, ⟨by decide, by decide⟩, by decide⟩,
    by decide, by decide, by decide⟩

private def partialArray : Input wide (fixture 15 (2^41)) 0x7fffffe000 0x200000 where
  resources := ⟨wide.ram,[2,15]⟩
  decoded := by decide +kernel
  placement := by decide
  distinct := large.distinct
  present := large.present
  supported := ⟨by constructor <;> decide +kernel, by decide, ⟨by decide, by decide⟩⟩

example {s : Early.State} (pre : Metadata.Descriptor.Resume partialArray.config s) (xs : Early.Bytes) :
    ∃ k out, 19 ≤ k ∧ k ≤ 22 ∧
      program.run partialArray.config.ram FrameMeta.resumePC
        (Metadata.Descriptor.extend partialArray.config s xs) (k + 64) =
          some (Metadata.Descriptor.loopPC,out) ∧
      Report.Word out.mem 0x7ffffffff0 8 (Early.read xs 4080 8) ∧
      program.step partialArray.config.ram Metadata.Descriptor.loopPC out = none := by
  have valid : Geometry.Suitable partialArray.config := by decide +kernel
  obtain ⟨k,out,lo,hi,steps,post⟩ := partialArray.descriptorRunToBoundary valid pre xs
  have last := partialArray.descriptorWord valid post (k := 63) (j := 6) (by decide +kernel) (by decide)
  obtain ⟨loc,blocked⟩ := partialArray.descriptorBlocked valid (by decide +kernel) post
  rw [loc,show Input.descriptorCount partialArray.config = 64 by decide +kernel] at steps
  exact ⟨k,out,lo,hi,steps,last,blocked⟩

end Partial
end Tests.DeviceTree
