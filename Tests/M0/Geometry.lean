import M0.Runtime.Geometry.ParserInput
import M0.Runtime.Geometry.Logger
import M0.Runtime.Geometry.Merge
import M0.Runtime.Geometry.Scan
import M0.Runtime.Geometry.Selection
import M0.Runtime.Geometry.Allocation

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

example {b : BootConfig} (hb : b.Valid) (lo : 0 < b.ram.base)
    (h : Suitable b) :
    Merge.MergeOK b ∧ Geometry.Selection.SelectOK (layoutFor b) ∧
    FrameMeta.ScanOK b (layoutFor b).regions ∧ room b :=
  ⟨h.mergeOK hb lo,h.selectOK hb lo,h.scanOK hb lo,h.room hb⟩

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
-- formula. All fixtures use the same two-page DTB reservation in the table.
private def check (limit dtb low first last count : Nat) : Bool :=
  let b := { bootConfig with ram := ⟨0x80000000,limit-0x80000000⟩, dtbReserve := limit-dtb }
  let l := layoutFor b
  let table := Allocator.seedFor l.regions (fun _ => 0)
  let m := Geometry.Selection.work (fun _ => 0) (fun _ => 0xff) table
  let r : RegMap := fun _ => 0
  let s : State := ⟨r.set 2 KernelInit.linked.second,m⟩
  decide (Suitable b) && Geometry.Selection.toCpus b == count &&
    match program.run b.ram Allocator.callPC s (Geometry.Selection.callBlocks b) with
    | some (pc,t) =>
      pc == Allocator.retPC && (Geometry.Selection.inspect l t).isSome &&
        (Runtime.Pools.lowEnd l).toNat == low &&
        (Runtime.Pools.highStart l).toNat == first && (Runtime.Pools.highEnd l).toNat == last
    | none => false

-- The RAM limit is below, equal to, or above the cut.
example : check 0xfffff000 0xffe00000 0xffe00000 0 0 53 = true := by kernel_rfl
example : check 0x100000000 0xffe00000 0xffe00000 0 0 57 = true := by kernel_rfl
example : check 0x180000000 0xffe00000 0xffe00000 0x100000000 0x180000000 59 = true := by kernel_rfl
-- The DTB ends at, straddles or starts at the cut.
example : check 0x180000000 0xffffe000 0xffffe000 0x100000000 0x180000000 55 = true := by kernel_rfl
example : check 0x180000000 0xfffff000 0xfffff000 0x100001000 0x180000000 54 = true := by kernel_rfl
example : check 0x180000000 0x100000000 0x100000000 0x100002000 0x180000000 58 = true := by kernel_rfl
-- The high range before the DTB wins ties. One more page flips the decision.
example : check 0x180002000 0x140000000 0x100000000 0x100000000 0x140000000 58 = true := by kernel_rfl
example : check 0x180003000 0x140000000 0x100000000 0x140002000 0x180003000 59 = true := by kernel_rfl
example : check 0x280000000 0x27fe00000 0x100000000 0x100000000 0x27fe00000 58 = true := by kernel_rfl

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

private def initial (n : Nat) : State :=
  ⟨Reserved.update (fun _ => 0) DecodeStart.initial,
   [⟨phys destination,0x3000,zeroBytes⟩,Metadata.slot Search.gapPA 8 0,
    Metadata.slot DecodeStart.src 8 ptr,Metadata.slot (DecodeStart.src+8) 8 (BitVec.ofNat 64 n),
    Metadata.slot (DecodeStart.src+16) 8 2,Metadata.slot (DecodeStart.src+24) 8 2,
    ⟨Decode.pos,32,zeroBytes⟩,Decode.blob above4G.dtb raw]⟩

private def recorded (n : Nat) : Bool :=
  match program.run above4G.ram DecodeStart.pc (initial n) 23 with
  | some (pf,t) =>
    pf == KA.reservations &&
    (access Search.gapPA 8 none t.mem).map Prod.fst == some 1 &&
    (access (phys destination) 8 none t.mem).map Prod.fst == some above4G.base &&
    (access (phys destination+8) 8 none t.mem).map Prod.fst == some above4G.bytes &&
    (access (phys destination+16) 1 none t.mem).map Prod.fst == some 8
  | none => false

example : recorded 16 = true := by decide +kernel
example : recorded 15 = false := by decide +kernel

example {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) :
    ∃ j, DecodeRoute.offset dt = some j ∧ DecodeRoute.Field i.config dt j :=
  DecodeRoute.field i

example [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) {s : State} (h : Suitable i.config)
    (c : Parser.Context i.config s.mem) (regs : Reserved.known s.regs CollectEnd.initial = true)
    (gp : bootGP s.regs)
    (rows : ∃ ds, View.hasSpan s.mem (Geometry.Normalize.input ds) ∧ CollectEnd.Pair i.config ds)
    (count : Report.Word s.mem Search.gapPA 8 2)
    (initrd : Report.Word s.mem (phys Regions.source) 8 0) :
    ∃ t, program.run i.config.ram CollectEnd.pc s 5386 = some (KA.extensionInit,t) ∧
      Report.Regions i.config t.mem := by
  obtain ⟨t,trace,d⟩ := Parser.publish i h c regs gp rows count initrd
  exact ⟨t,trace,d.regions⟩

end Iterator
end Tests.M0.Geometry
