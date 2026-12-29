import M0.Runtime.Geometry.DecodeRoute
import M0.Runtime.Geometry.ParserInput
import M0.Runtime.Geometry.Logger
import M0.Runtime.Geometry.Merge
import M0.Runtime.Geometry.Scan
import M0.Runtime.Geometry.Selection
import M0.Runtime.Geometry.Allocation
import M0.Runtime.Metadata.DescriptorRegion
import M0.Runtime.Metadata.Borrow.Mapping.Link

/-! Boundary cases for the boot geometry and the linked instruction
schedules. No machine image or externally produced execution log is used. -/

namespace Tests.M0.Geometry
open _root_.M0 _root_.M0.Runtime _root_.M0.Runtime.Geometry _root_.M0.Regions.Normalize

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

example : Suitable bootConfig ∧ Suitable {bootConfig with harts := 2} ∧
    Suitable {bootConfig with harts := 4} ∧ Suitable {bootConfig with harts := 8} := by
  decide +kernel

example : apBytes 1 = 0 ∧ apBytes 2 = 8192 ∧
    apBytes 513 = 513*4096 ∧ apBytes 514 = 515*4096 := by decide

private def shifted (pages : Nat) : BootConfig :=
  {bootConfig with ram := ⟨0x80001000,4096*pages⟩, firmwareBytes := 0x1ff000, harts := 514}
private def exactPages := (minimum (shifted 0) + 4095) / 4096

example : (shifted exactPages).Valid ∧ Suitable (shifted exactPages) :=
  ⟨by constructor <;> decide +kernel, by decide +kernel⟩
example : ¬ Suitable (shifted (exactPages - 1)) := by decide +kernel
example : ¬ Suitable {bootConfig with dtbBytes := bootConfig.dtbReserve} := by decide +kernel

-- See docs/m0-audit.md. This is a sizing fixture. No DTB with 514
-- CPUs has to be parsed in order to check these arithmetic boundaries.
open Metadata.Borrow.Captured in
theorem shiftedBudget :
    let b := shifted exactPages
    let c := Pools.Cursors.afterMetadata b
    exactPages = 1709 ∧ b.dtbStart = 0x804ae000 ∧
    FrameMeta.pageCount b.ram = 27 ∧ Metadata.Descriptor.covered b ∧
    (selectedCursor b).tail = 0x80493000 ∧ c.low.tail = b.dtb ∧
    (c.step 4096).1 = none ∧ Demand.rootLeft b 0 = 3 ∧
    [1709,1710,1711,1712].map (fun n =>
      directBytes (Pools.Cursors.afterMetadata (shifted n))) = [0,4096,8192,12288] := by
  decide +kernel

-- The same endpoint used by the linked machine-code contract. Merely
-- fitting the descriptor allocation does not suffice for the page walk.
open Metadata.Borrow in
theorem shiftedMapping :
    [1709,1710,1711,1712].map (fun n => Mapping.dest (shifted n)) =
      [Commit.panicPC,Commit.panicPC,Commit.panicPC,Leaf.done] := by
  decide +kernel

-- The four descriptor pages consume the whole pool. Even on the reference
-- board, reaching their last store does not guarantee a free page table.
private def exhausted : BootConfig :=
  {bootConfig with ram := ⟨0x801ff000,0x98000⟩, firmwareBytes := 4096, dtbReserve := 0x3000}

example : exhausted.SupportedBy MachCSL.bootMachine ∧ Suitable exhausted ∧
    Metadata.Descriptor.covered exhausted ∧
    ((Pools.Cursors.afterMetadata exhausted).step 4096).1 = none :=
  ⟨⟨by constructor <;> decide +kernel,by decide,by constructor <;> decide +kernel⟩,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

private def above4G : BootConfig :=
  {bootConfig with ram := ⟨0x80000000,0x100000000⟩, harts := 64}

example : 2^32 < above4G.ram.limit ∧ Merge.MergeOK above4G ∧
    Geometry.Selection.SelectOK (layoutFor above4G) ∧
    FrameMeta.ScanOK above4G (layoutFor above4G).regions := by
  have h : Suitable above4G := by decide +kernel
  have v : above4G.Valid := by constructor <;> decide
  exact ⟨by decide,h.mergeOK v (by decide),h.selectOK v (by decide),h.scanOK v (by decide)⟩

section Pools
open MachCSL _root_.M0.Early
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

-- Run the actual dispatcher from the caller through the lock release.
-- The independent expected endpoints also catch mistakes in the selection
-- formula. The expected count covers the allocator itself, independently
-- of the later logger and processor calls. All fixtures use a two-page DTB.
private def check (limit dtb low first last count : Nat) : Bool :=
  let b := { bootConfig with ram := ⟨0x80000000,limit-0x80000000⟩, dtbReserve := limit-dtb }
  let l := layoutFor b
  let table := Allocator.seedFor l.regions (fun _ => 0)
  let m := Geometry.Selection.work (fun _ => 0) (fun _ => 0xff) table
  let r : RegMap := fun _ => 0
  let s : State := ⟨r.set 2 KernelInit.linked.second,m⟩
  decide (Suitable b) && Geometry.Selection.callBlocks b == count &&
    match program.run b.ram Allocator.callPC s count with
    | some (pc,t) =>
      pc == Allocator.retPC && (Geometry.Selection.inspect l t).isSome &&
        (Runtime.Pools.lowEnd l).toNat == low &&
        (Runtime.Pools.highStart l).toNat == first && (Runtime.Pools.highEnd l).toNat == last
    | none => false

-- The RAM limit is below, equal to, or above the cut.
example : check 0xfffff000 0xffe00000 0xffe00000 0 0 42 = true := by kernel_rfl
example : check 0x100000000 0xffe00000 0xffe00000 0 0 46 = true := by kernel_rfl
example : check 0x180000000 0xffe00000 0xffe00000 0x100000000 0x180000000 48 = true := by kernel_rfl
-- The DTB ends at, straddles or starts at the cut.
example : check 0x180000000 0xffffe000 0xffffe000 0x100000000 0x180000000 44 = true := by kernel_rfl
example : check 0x180000000 0xfffff000 0xfffff000 0x100001000 0x180000000 43 = true := by kernel_rfl
example : check 0x180000000 0x100000000 0x100000000 0x100002000 0x180000000 47 = true := by kernel_rfl
-- The high range before the DTB wins ties. One more page flips the decision.
example : check 0x180002000 0x140000000 0x100000000 0x100000000 0x140000000 47 = true := by kernel_rfl
example : check 0x180003000 0x140000000 0x100000000 0x140002000 0x180003000 48 = true := by kernel_rfl
example : check 0x280000000 0x27fe00000 0x100000000 0x100000000 0x27fe00000 47 = true := by kernel_rfl

end Pools

section Iterator
open MachCSL _root_.M0.Early _root_.M0.Mapped _root_.M0.Regions
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- A 16-byte field deliberately starts at an odd offset. It describes
a 4 GiB bank, so a truncated 32-bit size would be zero. -/
private def raw : File := ⟨17,[0x00000000010000000000008000000000aa]⟩
private def ptr := Rust.linearVA above4G.dtb + 1
private def zeroBytes : Bytes := fun _ => 0

example : (BigEndian.Eight.fromFile raw 1).value = above4G.base ∧
    (BigEndian.Eight.fromFile raw 9).value = above4G.bytes := by decide +kernel
example : (BigEndian.Eight.fromFile ⟨8,[0xefcdab8967452301]⟩ 0).assembled =
    0x0123456789abcdef := by decide +kernel

private def initial (w : Fdt.Widths) (data : File) (n : Nat) : State :=
  ⟨Reserved.update (fun _ => 0) DecodeStart.initial,
   [⟨phys destination,0x3000,zeroBytes⟩,Metadata.slot Search.gapPA 8 0,
    Metadata.slot DecodeStart.src 8 ptr,Metadata.slot (DecodeStart.src+8) 8 (BitVec.ofNat 64 n),
    Metadata.slot (DecodeStart.src+16) 8 (BitVec.ofNat 64 w.address.count),
    Metadata.slot (DecodeStart.src+24) 8 (BitVec.ofNat 64 w.size.count),
    ⟨Decode.pos,32,zeroBytes⟩,Decode.blob above4G.dtb data]⟩

private def recorded (w : Fdt.Widths) (data : File) (a z : PAddr) (n : Nat) : Bool :=
  match program.run above4G.ram DecodeStart.pc (initial w data n) (DecodeRoute.blocks w) with
  | some (pf,t) =>
    pf == KA.reservations &&
    (access Search.gapPA 8 none t.mem).map Prod.fst == some 1 &&
    (access (phys destination) 8 none t.mem).map Prod.fst == some a &&
    (access (phys destination+8) 8 none t.mem).map Prod.fst == some z &&
    (access (phys destination+16) 1 none t.mem).map Prod.fst == some 8
  | none => false

example : recorded .wide raw above4G.base above4G.bytes 16 = true := by decide +kernel
example : recorded .wide raw above4G.base above4G.bytes 15 = false := by decide +kernel

-- Set the sign bit in every single-cell field. For double-cell
-- fields exercise a nonzero upper word. Each payload is unaligned.
example : recorded ⟨.one,.one⟩ ⟨9,[0x97f0cd90aa719280aa]⟩
    0x809271aa 0x90cdf097 8 = true := by decide +kernel
example : recorded ⟨.one,.two⟩ ⟨13,[0x97f0cd9001000000aa719280aa]⟩
    0x809271aa 0x190cdf097 12 = true := by decide +kernel
example : recorded ⟨.two,.one⟩ ⟨13,[0x97f0cd90aa71928001000000aa]⟩
    0x1809271aa 0x90cdf097 12 = true := by decide +kernel

end Iterator
end Tests.M0.Geometry
