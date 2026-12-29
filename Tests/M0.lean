import Tests.M0.Contracts
import Tests.M0.Instruction
import Tests.M0.Reloc
import Tests.M0.CpuMap
import Tests.M0.Iterator
import Tests.M0.Node
import Tests.M0.Allocation
import Tests.M0.Spill
import Tests.M0.Descriptors
import Tests.M0.Classified
import Tests.M0.FrameAllocator
import Tests.M0.Insert
import Tests.M0.Buddy
import Tests.M0.PoolCalls
import Tests.M0.Geometry
import Tests.M0.Selection
import Tests.M0.APFallback
import Tests.M0.Pipeline
import Tests.M0.Borrow
import Tests.M0.BorrowCapture
import Tests.M0.BorrowAllocate
import Tests.M0.BorrowInstall
import Tests.M0.BorrowFollow
import Tests.M0.BorrowLeaf
import Tests.M0.BorrowLeave
import Tests.M0.Track
import Tests.M0.Scan
import Tests.M0.Construct
import Tests.M0.Walk
import Tests.M0.PadIntegral
import Tests.M0.Normalize
import Tests.M0.Atomic
import Tests.M0.Cache
import Tests.M0.DeviceTree
import MachCSL.Tactic.Elf
import M0

/-! Small loader fixtures for machines without a local Asterinas checkout.
The real linked ELF is checked separately by tools/verify_m0.lean. -/

namespace Tests.M0
open _root_.M0

-- Ziccif fetches an aligned word in one operation. At the other
-- halfword alignment the two halves must occur in address order.
example :
    let entry := KA.kernelBase + 0x1000
    let pa := KA.highPA entry
    let jump := rv_pc% KA._start [76]
    let word : BootTrace := {prevFetch := (jump, 4), lastFetch := (pa, 4)}
    let halves : BootTrace := {prevFetch := (pa + 2, 2), lastFetch := (pa + 4, 2)}
    word.highFetch jump entry = true ∧
    halves.highFetch jump (entry + 2) = true ∧
    ({word with lastFetch := (pa, 2)} : BootTrace).highFetch jump entry = false ∧
    ({halves with prevFetch := (pa, 2)} : BootTrace).highFetch jump (entry + 2) = false := by
  decide +kernel

private def field (offset value : Nat) := value <<< (8 * offset)

private def tiny (size := 260) (pa := 0x80200000) (flags := 5) (count := 1)
    (memsz := 8) (machine := 243) (entry := 0x80200000) (word := 0x297) : File :=
  let header := 0x010102464c457f + field 16 2 + field 18 machine + field 20 1 +
    field 24 entry + field 32 64 + field 52 64 + field 54 56 + field 56 count
  let segment := 1 + field 4 flags + field 8 256 + field 16 pa + field 24 pa +
    field 32 4 + field 40 memsz + field 48 4
  ⟨size, [header + field 64 segment + field 120 segment + field 256 word +
    field 260 0xaa]⟩

/-- Bytes immediately after p_filesz are not copied into BSS. -/
example : ((tiny (size := 261)).load.map fun img =>
    (img.word img.entry, img.word (img.entry + 4))) = some (0x297#32, 0#32) := by
  decide +kernel

example : (tiny (size := 63)).load.isSome = false := by decide +kernel
example : (tiny (size := 259)).load.isSome = false := by decide +kernel
example : (tiny (flags := 6)).load.isSome = false := by decide +kernel
example : (tiny (count := 2)).load.isSome = false := by decide +kernel
example : (tiny (memsz := 3)).load.isSome = false := by decide +kernel
example : (tiny (machine := 62)).load.isSome = false := by decide +kernel
example : (tiny (entry := 0x80200004)).load.isSome = false := by decide +kernel
example : (tiny (pa := 0x88000000) (entry := 0x88000000)).load.isSome = false := by decide +kernel

example : (File.pack ⟨#[0x97, 2, 0, 0]⟩).chunks = [0x297] := by decide +kernel

/-- Change AUIPC to LUI with the same destination. Both retire, but only
AUIPC writes the handoff PC to t0. -/
example : (tiny (word := 0x297)).load.map Image.firstStep = some true := by decide +kernel
example : (tiny (word := 0x2b7)).load.map Image.firstStep = some false := by decide +kernel

section MemorySize
open MachCSL Regions.Normalize

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def smallBank : BootConfig :=
  { bootConfig with ram := ⟨bootConfig.ram.base, 64 * 1024 * 1024⟩ }
private def largeBank : BootConfig :=
  { bootConfig with ram := ⟨bootConfig.ram.base, 256 * 1024 * 1024⟩ }

private def wider : MachineConfig := ⟨16,smallBank.ram⟩

private theorem widerOk : wider.SailCompatible :=
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩

section
local instance : Board := ⟨wider,widerOk⟩

example : cpus.length = 16 := by decide
example : (bootHid (⟨15,by decide⟩ : CPU)).toNat = 15 := by decide
example : (bootRun (bootProg (bootHid (⟨15,by decide⟩ : CPU))) bootSeed).isSome = true :=
  by decide +kernel
example : LeanRV64D.Functions.matching_pma_region bootPMA (.Physaddr 0x84000000#64) 1 =
    none := by decide +kernel
end

private def largeBoard : MachineConfig := ⟨8,largeBank.ram⟩
private theorem largeOk : largeBoard.SailCompatible :=
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩

section
local instance : Board := ⟨largeBoard,largeOk⟩

-- The final page is above the end of the generated 128 MiB region.
example (img : BootImage) (g : GState) (cpu : CPU) :
    LeanRV64D.Functions.matching_pma_region ((bootWitness img g).m.regs cpu .pma_regions)
      (.Physaddr 0x8ffff000#64) 4096 = some ramRegion :=
  (bootShape_bootWitness img g).2.2.1.pma_match cpu (by decide) (by decide) (by decide)
example : LeanRV64D.Functions.matching_pma_region bootPMA (.Physaddr 0x90000000#64) 1 =
    none := by decide +kernel
end

example : (MachineConfig.mk 32 ⟨0x100000000,2^31⟩).SailCompatible :=
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩
example : ¬(MachineConfig.mk 8 ⟨0x80000001,4096⟩).SailCompatible :=
  fun h => absurd h.basePage (by decide)
example : ¬(MachineConfig.mk 8 ⟨0x80000000,4097⟩).SailCompatible :=
  fun h => absurd h.sizePage (by decide)
example : ¬(MachineConfig.mk 8 ⟨2^56,4096⟩).SailCompatible :=
  fun h => absurd h.physical (by decide)
example : ¬(MachineConfig.mk 8 ⟨0x2000000,4096⟩).SailCompatible :=
  fun h => absurd h.aboveDevices (by decide)

private theorem smallFits : smallBank.SupportedBy bootMachine :=
  ⟨by constructor <;> decide, by decide, ⟨by decide,by decide⟩⟩

example : KA.linked.Valid smallBank.ram := by constructor <;> decide +kernel
example : smallBank.dtbStart = 0x83e00000 ∧ largeBank.dtbStart = 0x8fe00000 := by decide
example : (tiny (pa := 0x84000000) (entry := 0x84000000)).load.isSome = true := by decide +kernel
example : (File.loadFor (tiny (pa := 0x84000000) (entry := 0x84000000)) smallBank).isSome =
    false := by decide +kernel
example : (File.loadFor (tiny (pa := 0x88000000) (entry := 0x88000000)) largeBank).isSome =
    true := by decide +kernel
example : (File.loadFor (tiny (pa := 0x83e00000) (entry := 0x83e00000)) smallBank).map
    (fun img => img.fits smallBank) = some false := by decide +kernel
example : (File.loadFor tiny { bootConfig with ram := ⟨1,2^64⟩ }).isSome = false := by decide +kernel
example : ¬largeBank.SupportedBy bootMachine := fun h => absurd h.bank.2 (by decide)
example : largeBank.SupportedBy ⟨4,largeBank.ram⟩ :=
  ⟨by constructor <;> decide, by decide, ⟨by decide,by decide⟩⟩
private theorem fourFits : ({smallBank with harts := 4} : BootConfig).SupportedBy bootMachine :=
  ⟨by constructor <;> decide,by decide,smallFits.bank⟩
example : (fourFits.hart ⟨3,by decide⟩ : CPU).val = 3 := rfl
example : ¬({smallBank with harts := 9} : BootConfig).SupportedBy bootMachine :=
  fun h => absurd h.harts (by decide)
example : ¬({smallBank with harts := 0} : BootConfig).Valid :=
  fun h => absurd h.hartsPos (by decide)
example : ¬({smallBank with ram := ⟨0x80000000, 4 * 1024 * 1024⟩} : BootConfig).Valid :=
  fun h => absurd h.room (by decide)
example : ¬({smallBank with dtbBytes := smallBank.dtbReserve + 1} : BootConfig).Valid :=
  fun h => absurd h.blob (by decide)

example : FrameMeta.fitsGap (layoutFor smallBank) ∧ FrameMeta.fitsGap (layoutFor largeBank) :=
  ⟨by decide +kernel,by decide +kernel⟩
example : FrameMeta.pageCount smallBank.ram = 256 ∧ FrameMeta.pageCount largeBank.ram = 1024 :=
  by decide
example : FrameMeta.pageCount ⟨0, 65 * 4096⟩ = 2 := by decide

-- Rounding down the tracked range adds one frame at this base.
example : FrameMeta.trackedBase ⟨0x80001000,64*4096⟩ = 0x80000000 ∧
    FrameMeta.frameCount ⟨0x80001000,64*4096⟩ = 65 ∧
    FrameMeta.pageCount ⟨0x80001000,64*4096⟩ = 2 := by decide

private def offsetBank : BootConfig :=
  {smallBank with ram := ⟨0x80001000,smallBank.ram.size-4096⟩,firmwareBytes := 0x1ff000}

example : offsetBank.Valid := by constructor <;> decide
example : Merge.MergeOK offsetBank :=
  Runtime.Geometry.Normalize.mergeOK (by constructor <;> decide +kernel)
example : FrameMeta.trackedStart offsetBank = 0x80000000 ∧ offsetBank.limit = 0x84000000 ∧
    FrameMeta.pageCount offsetBank.ram = 256 := by decide

example : Processors.Request.bytesFor 1 = 0 ∧ Processors.Request.bytesFor 2 = 4096 ∧
    Processors.Request.bytesFor 513 = 4096 ∧ Processors.Request.bytesFor 514 = 8192 := by decide

example : Runtime.room {smallBank with harts := 16} := by decide +kernel
example : ¬Runtime.room {smallBank with harts := 16385} := by decide +kernel

/-- The image and DTB fit, but the single page between them cannot
hold the metadata for the entire bank. -/
private def narrowGap : BootConfig :=
  { bootConfig with ram := ⟨bootConfig.ram.base,
      kernelEnd.toNat - bootConfig.ram.base + 4096 + bootConfig.dtbReserve⟩ }

example : narrowGap.Valid := by constructor <;> decide +kernel
example : (layoutFor narrowGap).Valid := by constructor <;> decide +kernel
example : ¬FrameMeta.fitsGap (layoutFor narrowGap) := by decide +kernel

example : Allocator.SelectOK (layoutFor offsetBank) := by intro r xs vs; kernel_rfl

example : FrameMeta.ScanOK offsetBank (layoutFor offsetBank).regions := by
  intro r xs vs ro dt
  kernel_rfl

end MemorySize

section Binary

open MachCSL

private def fixture : Image := (tiny).load.get (by decide +kernel)

private def direct : List Binary.Row :=
  elf_rows% fixture [0x80200000, 0x80200004]

example : direct = Bare.prefixRows.take 1 := by rfl
example : fixture.physical? 0x80200002 = none := by decide +kernel
example : fixture.physical? 0x80200004 = none := by decide +kernel
example : fixture.decodeAt 0x80200001 = none := by rfl
example : fixture.decodeAt 0x80200000 = some auipcT0 := by
  apply Binary.Image.decodeAt_sound fixture _ 0x80200000 direct[0] <;> decide +kernel

/-- error: range ends inside an instruction at PC 2149580802 -/
#guard_msgs in
example : List Binary.Row := elf_rows% fixture [0x80200000, 0x80200002]

private def compressed : Binary.Snapshot := [⟨0x1000, 6, 0x0001137d8512⟩]
private def shortPair : Binary.Code := rv_code% compressed [0x1000, 0x1004]

example : shortPair.map Prod.fst = [0x1000, 0x1002] := by decide +kernel
example : shortPair[0].2.op = .add 10 0 4 := by rfl
example : shortPair[1].2.op = .addi 6 6 4095 := by rfl
example : Binary.lookup compressed 0x1004 = none := by decide +kernel

/-- error: missing fetch window at PC 4100 -/
#guard_msgs in
example : Binary.Code := rv_code% compressed [0x1000, 0x1006]

/-- A synthetic ELF section table with one defined symbol. -/
private def symbols (other := 0) (link := 2) (length := 4) (size := 588) : File :=
  let hdr := field 40 256 + field 58 64 + field 60 4
  let tab := field 4 2 + field 24 512 + field 32 72 + field 40 link + field 56 24
  let str := field 4 3 + field 24 584 + field 32 length
  let sym := 1 + field 6 3 + field 8 0x80200000
  ⟨size, [hdr + field 320 tab + field 384 str + field 536 sym + field 560 (other * sym)
    + field 584 0x626100]⟩

private def resolve (f : File) (s : String) :=
  f.symbols?.bind fun t => t.resolve s

example : resolve (symbols) "ab" = some (1, 0x80200000) := by decide +kernel
example : resolve (symbols) "a" = none := by decide +kernel
example : resolve (symbols (other := 1)) "ab" = none := by decide +kernel
example : resolve (symbols (link := 5)) "ab" = none := by decide +kernel
example : resolve (symbols (length := 3)) "ab" = none := by decide +kernel
example : resolve (symbols (size := 587)) "ab" = none := by decide +kernel
example : fixture.checkSymbols KA.bindings = false := by decide +kernel
example : ({ fixture with file := symbols } : Image).checkSymbols
    [⟨"ab", 1, 0x80200000⟩] = true := by decide +kernel
example : ({ fixture with file := symbols } : Image).checkSymbols
    [⟨"ab", 1, 0x80200004⟩] = false := by decide +kernel

/-- One real ALU instruction, followed by a taken branch. Changing the low
byte produces the fall-through PC, so the same path can no longer close. -/
example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (c : MConf) (hc : Mapped.Config (GF := GF) c) (r : RegMap) (xs : Block.Slots) :
    (Mapped.executor cpu c hc).Proves (rv_pc% KA.infoSlow [27]) ⟨r.set 13 0, xs⟩ Rust.PostFdt.test2Rows
      (rv_pc% KA.infoSlow [49]) ⟨(r.set 13 0).set 14 0, xs⟩ := by
  machine_step
  symexec_until (rv_pc% KA.infoSlow [49])

/-- With a nonzero low byte, stop before C.BEQZ and prove fall-through. -/
example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (c : MConf) (hc : Mapped.Config (GF := GF) c) (r : RegMap) (xs : Block.Slots) :
    (Mapped.executor cpu c hc).Proves (rv_pc% KA.infoSlow [27]) ⟨r.set 13 1, xs⟩ Rust.PostFdt.test2Rows
      (rv_pc% KA.infoSlow [29]) ⟨(r.set 13 1).set 14 1, xs⟩ := by
  fail_if_success symexec_until (rv_pc% KA.infoSlow [49])
  symexec_until (rv_pc% KA.infoSlow [28])
  machine_step
  exact Binary.Executor.finish

end Binary

section BootBlock

open MachCSL

/-- The prefix certificate must check the individual words. A genuine
entry instruction alone cannot justify the rest of the prefix. -/
example : (tiny).load.map (fun img => Bare.matchesELF img Bare.entryPC (Bare.prefixRows.take 1)) =
    some true := by decide +kernel

example : (tiny (word := 0x2b7)).load.map
    (fun img => Bare.matchesELF img Bare.entryPC (Bare.prefixRows.take 1)) =
    some false := by decide +kernel

example : (tiny).load.map
    (fun img => Bare.matchesELF img Bare.entryPC (Bare.prefixRows.take 2)) =
    some false := by decide +kernel

private def zeroRegs : RegMap := fun _ => 0

/-- If the alignment check would jump to bsp_unreachable_pa, the
straight-line certificate must reject the state. -/
example : Bare.checks (rv_pc% KA._start [5]) (zeroRegs.set 6 1)
    [Bare.base 0x0e031263 (.branch .BNE 6 0 0xe4)] = false := by decide +kernel

/-- A store with the same encoding but an unaligned target is rejected. -/
example : Bare.checks (rv_pc% KA._start [16]) (zeroRegs.set 28 (KA.highPA KA.loadedOffset + 1))
    [Bare.base 0x006e3023 (.sd 28 6)] = false := by decide +kernel

/-- The symbolic exit preserves both SBI arguments for any input file. -/
example (r : RegMap) :
    (finalRegs r).get 10 = r.get 10 ∧ (finalRegs r).get 11 = r.get 11 ∧
    (finalRegs r).get 2 = KA.sp ∧
    (finalRegs r).get 5 + BitVec.signExtend 64 (PcRel.lo12 highPC KA.bssStart) = KA.bssStart := by
  simp +decide [finalRegs, Switch.jumpRegs, Bare.fenceRegs, RegMap.get, RegMap.set, highPC, KA.bsp_boot_virt]

end BootBlock

section HighMapping

open MachCSL LeanRV64D LeanRV64D.Functions

private def vpn := PagingMode.sv48.vpnOf highPC
private def aliasVpn := PagingMode.sv48.vpnOf (highPC + 0x40000)
private def nextVpn := PagingMode.sv48.vpnOf (highPC + 0x1000)
private def entry := pageEntry 1 vpn (pagePpn 1 KA.basePPN vpn) (bootLeaf KA.basePPN) (KA.bootL2 + 8)

/-- A translation 64 pages ahead hits the same slot with a different
physical address. The immediately adjacent page uses a different slot. -/
example : tlbHash vpn = tlbHash aliasVpn ∧ tlbHash vpn ≠ tlbHash nextVpn ∧
    match_TLB_Entry entry 0 0 (BitVec.signExtend 47 aliasVpn) .S_Stage = true ∧
    tlb_get_ppn PagingMode.sv48.width entry aliasVpn =
      (highPA + 0x40000).extractLsb' 12 44 := by decide +kernel

private theorem same_alias : sameLeafIndices 1 3 vpn aliasVpn := by
  intro i hi hj
  obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals decide +kernel

private theorem same_next : sameLeafIndices 1 3 vpn nextVpn := by
  intro i hi hj
  obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals decide +kernel

example (tlb : Tlb) (h : lowTlb tlb) :
    let filled := Sail.vectorUpdate tlb (tlbHash vpn) (some entry)
    bootTlbOk 1 filled aliasVpn KA.basePPN (KA.bootL2 + 8) ∧
    bootTlbOk 1 filled nextVpn KA.basePPN (KA.bootL2 + 8) := by
  have hf := (h.high (KA.bootL2 + 8)).fill
  exact ⟨hf _ same_alias, hf _ same_next⟩

example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (dq : Iris.DFrac) (c : MConf)
    (hok : PagingMode.sv48.SConfKpt (GF := GF) c KA.rootPPN false) :
    transSpecX cpu c (highPage (GF := GF) cpu dq) (highPC + 0x40000) (highPA + 0x40000) := by
  have ht := high_translation cpu dq c hok (highPC + 0x40000)
    (by unfold PagingMode.canonical; decide +kernel) same_alias
  rw [show paOf (pagePpn 1 KA.basePPN (PagingMode.sv48.vpnOf (highPC + 0x40000))) (highPC + 0x40000) =
    highPA + 0x40000 by decide +kernel] at ht
  exact ht

/-- The first VPN past the mapping must require a new leaf. -/
example : ¬sameLeafIndices 1 3 vpn (PagingMode.sv48.vpnOf 0xffffffff80400000) :=
  fun h => (by decide +kernel : vpnIdx vpn 1 ≠ vpnIdx (PagingMode.sv48.vpnOf 0xffffffff80400000) 1)
    (h 1 (by decide) (by decide))

end HighMapping

section RustEntry

open MachCSL

/-- The level-3 direct map also covers the last RAM byte, whereas a
four-byte instruction needs an intact fetch window in the high leaf. -/
example : Mapped.physLinear 0xffff800087ffffff = 0x87ffffff := by decide +kernel
example : Mapped.fetchOK 0xffffffff803ffffc := by decide +kernel
example : ¬Mapped.fetchOK 0xffffffff803ffffe := by decide +kernel

example : Bss.startVA.toNat + Bss.size = Bss.endVA.toNat ∧ Bss.size = 15352 := by
  decide +kernel

example : Sbi.message.length = 17 ∧ Sbi.lastCall + 4 = Rust.afterPrint := by decide +kernel

example : Sbi.resultRegs (fun _ => 0) 7 9 10 = 7 ∧
    Sbi.resultRegs (fun _ => 0) 7 9 11 = 9 := by decide +kernel

/-- Small embedded header fixtures. `fits` additionally rejects a size
that is inconsistent with the DTB file supplied by the loader. -/
private def header (n declared : Nat) (magic : Nat := 0xedfe0dd0) : File :=
  ⟨n, [magic + field 7 declared]⟩

example : Dtb.bankAt? (header 40 40) 25 = none := by decide +kernel
example : Dtb.fitsFor { bootConfig with dtbReserve := 40 } (header 41 41) = false := by decide +kernel
example : Dtb.fits (header 40 40) = true := by decide +kernel
example : Dtb.fits (header 40 40 0) = false := by decide +kernel
example : Dtb.fits (header 39 39) = false := by decide +kernel
example : Dtb.fits (header 40 41) = false := by decide +kernel

example (dt : File) (h : Dtb.fits dt = true) :
    Rust.Fdt.Accepts (Dtb.byte dt) := (Dtb.readable h).1

end RustEntry

section DeviceTree

open MachCSL

/-- Every sampled bit of the input mask refers to a byte. A change in
an unobserved byte is allowed, a mismatch in either sampled byte fails. -/
private def sample : Early.Sample := ⟨4, 3, 5, 0x330011⟩
private def bytes (x y z : BitVec 8) : Early.Bytes
  | 4 => x
  | 5 => y
  | 6 => z
  | _ => 0

example : sample.matchesBytes (bytes 0x11 0xff 0x33) = true := by decide +kernel
example : sample.matchesBytes (bytes 0x10 0 0x33) = false := by decide +kernel
example : sample.matchesBytes (bytes 0x11 0 0x32) = false := by decide +kernel

/-- The final aligned doubleword is allowed. Misalignment and crossing
the high leaf or the end of RAM must be rejected. -/
example : Copy.Range 0xffffffff803ffff8 8 := by decide +kernel
example : ¬ Copy.Range 0xffffffff803ffff8 16 := by decide +kernel
example : ¬ Copy.Range (Copy.infoSrc + 1) 8 := by decide +kernel
example : Early.legal 0xffff800087fffff8 8 = true := by decide +kernel
example : Early.legal 0xffff800088000000 8 = false := by decide +kernel
example : Early.legal (Copy.infoSrc + 1) 8 = false := by decide +kernel

example : (Early.Span.mk 0x80000000 8 (fun _ => 0)).covers 0x80000004 8 = false := by
  decide +kernel

example : Copy.infoSize = 1550 * 8 ∧ Reset.program.length = 23 := by decide +kernel
example : chosenPCs.length = 1342 ∧ chosenPCs.Nodup := chosen_count

example : regionPCs.length = 1608 ∧ regionPCs.Nodup := region_count

/- A count of kernel instruction visits with no failed SCs. The BSS
guard runs once more after the last store. The two parser certificates
carry their own schedules, including revisits to shared code. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
example : Reset.postPCs.length + (Bss.size - 1) * Bss.loopRows.length + 1 +
    Early.chosenSites.length + Args.program.length + Regions.sites.length = 111563 := by
  decide +kernel

example : iteratorPCs.length = 2016 ∧ iteratorPCs.Nodup := iterator_count

/- Count the record initialization, the 1536-word copy and the checked
device-tree call schedule. Each loop body occurs once in the code list. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
example : 111563 + Regions.initRows.length + 511 * Regions.loopRows.length +
    1535 * (Copy.loopAt KA.linked).length + Regions.Search.program.length = 133729 := by
  decide +kernel

example (xs : Early.Bytes) (i : Nat) (hi : i % 24 < 17) :
    Regions.Fill.filled xs i = 0 := by rw [Regions.Fill.filled, ite_eq_left hi]

example (xs : Early.Bytes) (i : Nat) (hi : 17 ≤ i % 24) :
    Regions.Fill.filled xs i = xs i := by rw [Regions.Fill.filled, ite_eq_right (by omega)]

example : dramPCs.length = 2283 ∧ dramPCs.Nodup := dram_count
example : 133729 + Regions.Dram.program.length = 134065 := by decide +kernel
example : collectPCs.length = 2368 ∧ collectPCs.Nodup := collect_count
example : normalizedPCs.length = 2684 ∧ normalizedPCs.Nodup := normalized_count
example : publishedPCs.length = 2724 ∧ publishedPCs.Nodup := published_count
example : isaPCs.length = 3621 ∧ isaPCs.Nodup := isa_count
example : extensionsPCs.length = 3655 ∧ extensionsPCs.Nodup := extensions_count
example : allocatorPCs.length = 3767 ∧ allocatorPCs.Nodup := allocator_count
example : loggerPCs.length = 3857 ∧ loggerPCs.Nodup := logger_count
example : processorsPCs.length = 4190 ∧ processorsPCs.Nodup := processors_count
example : cpuLocalPCs.length = 4200 ∧ cpuLocalPCs.Nodup := cpuLocal_count
example : metaPCs.length = 4208 ∧ metaPCs.Nodup := meta_count
example : formatPCs.length = 4432 ∧ formatPCs.Nodup := format_count.2

example : FrameMeta.formatRecord (fun _ => 0) = false := by decide +kernel

example : Early.keepsRegs [3,4] FrameMeta.Sites.all.flatten = true := by decide +kernel
example : Early.keepsRegs [3,8] FrameMeta.Sites.all.flatten = false := by decide +kernel
example : Early.Act.keeps 3 (.alu 3 (.srl 12 16)) = false := by decide +kernel

/- Reading gp is permitted. Any instruction that could change it must
fail the preservation test, even if its effect is input-dependent. -/
example : Early.Act.keeps 3 (.core (.simple (.addi 10 3 0))) = true := by decide +kernel
example : Early.Act.keeps 3 (.core (.simple (.addi 3 10 0))) = false := by decide +kernel
example : Early.Act.keeps 3 (.core (.jalr 3 1 0)) = false := by decide +kernel
example : Early.Act.keeps 3 (.load .ld 3 2 0) = false := by decide +kernel
example : Early.Act.keeps 3 (.store .sd 2 3 0) = true := by decide +kernel

/- Schedule accounting for the same no-retry path as above. This
checks the sum of visits, without asserting termination or a time bound. -/
open Regions

private def copyVisits (n : Nat) :=
  Copy.rows.length + (n / 8 - 1) * (Copy.loopAt KA.linked).length

example : 134065 + (Early.replay Reserved.table Reserved.route).length +
    Collect.program.length = 267185 := by
  rw [Reserved.counts.1, Collect.counts.1]

example : 267185 + Normalize.Align.program.length + 512 * Normalize.loopRows.length +
    Normalize.invokeRows.length + copyVisits 0x3000 + Normalize.Merge.program.length +
    copyVisits 0x3008 + Normalize.Restore.rows.length = 286217 := by
  rw [Normalize.Align.counts.1, Normalize.Merge.counts.1, Normalize.Restore.count]
  decide +kernel

example : 286217 + Publish.extraRows.length + copyVisits Copy.infoSize = 294031 := by
  decide +kernel

example : 294031 + (KernelInit.rows KernelInit.linked).length + KernelInit.Cpus.program.length +
    KernelInit.Isa.program.length + Extensions.extraRows.length = 331613 := by
  rw [KernelInit.counts.1, KernelInit.Cpus.counts.1, KernelInit.Isa.count]
  decide +kernel

example : 331613 + Allocator.enterRows.length + Allocator.program.length +
    Logger.extraRows.length + KernelInit.Processors.program.length +
    Processors.Bsp.rows.length + CpuLocal.extraRows.length = 357472 := by
  rw [Allocator.counts.1, Allocator.counts.2.2, Logger.count, KernelInit.Processors.count.1,
    Processors.Bsp.count]
  decide +kernel

example : 357472 + CpuLocal.publishRows.length + FrameMeta.program.length +
    FrameMeta.logRows.length = 357764 := by
  rw [CpuLocal.publish_count.1, FrameMeta.counts.2, format_count.1]

example : Allocator.chosen.start = 0x80290000 ∧
    Allocator.chosen.size = 0x7b70000 := by decide +kernel

example : Allocator.initial.Fits Allocator.initial.tail (512 * 4096) :=
  FrameMeta.fits_initial

example : (Allocator.initial.advance Allocator.initial.tail FrameMeta.requiredBytes).tail =
    0x80490000 := by decide +kernel

example : ¬Allocator.initial.Fits (Allocator.initial.tail + 1) 4096 := by
  unfold Allocator.Cursor.Fits
  decide +kernel

example : ¬Allocator.initial.Fits Allocator.initial.tail (31601 * 4096) := by
  unfold Allocator.Cursor.Fits
  decide +kernel

example : ¬(Allocator.initial.advance Allocator.initial.tail FrameMeta.requiredBytes).Fits
    Allocator.initial.tail 4096 := by
  unfold Allocator.Cursor.Fits
  decide +kernel

example : ¬Allocator.Cursor.Fits ⟨0xfffffffffffff000,0xffffffffffffffff⟩
    0xfffffffffffff000 4096 := by
  unfold Allocator.Cursor.Fits
  decide +kernel

end DeviceTree

section Relink

open MachCSL LeanRV64D Iris Iris.BI _root_.M0.Bare _root_.M0.Mapped

/-- This fixture changes the stack, BSS extent and both code locations.
EARLY_INFO now comes first, with DEVICE_TREE immediately after it. -/
private def moved : KernelLayout :=
  { KA.linked with
    stackTop := KA.stackTop - 0x100
    high := KA.bsp_boot_virt + 0x200
    bssLoop := KA.bsp_zero_bss_loop + 0x200
    bssExit := KA.bsp_zero_bss_end + 0x200
    bssStart := KA.bssStart + 8
    bssEnd := KA.bssEnd + 0x100
    earlyInfo := KA.bssStart + 8
    deviceTree := KA.bssStart + 8 + 0x3078
    parseRegions := rv_pc% KA.parse_memory_regions [254]
    memcpy := KA.memcpy + 0x2000
    memcpyImpl := KA.memcpyImpl + 0x2000 }

private theorem movedBss : Bss.Placement moved :=
  ⟨by constructor <;> decide +kernel, rfl⟩

-- Reserving the FDT first still leaves the complete early-info body.
-- Both status words and the FDT itself must have disappeared from the gaps.
example :
    let info := moved.phys moved.earlyInfo
    let tree := moved.phys moved.deviceTree
    let free := Bss.remaining (moved.phys moved.bssStart) (moved.phys moved.bssEnd) tree info
    free.any (Bss.Gaps.covers info 0x3070) = true ∧
    free.any (Bss.Gaps.covers (info + 0x3070) 4) = false ∧
    free.any (Bss.Gaps.covers tree 1) = false ∧
    free.any (Bss.Gaps.covers (tree + 56) 4) = false := by decide +kernel

example : ¬ KernelLayout.Valid {moved with deviceTree := moved.deviceTree - 8} := by
  intro h
  have slots := h.globals
  revert slots
  decide +kernel

example : ¬ KernelLayout.Valid {moved with deviceTree := moved.deviceTree + 1} := by
  intro h
  have slots := h.globals
  revert slots
  decide +kernel

private theorem movedCopy : Copy.Placement moved :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

example : ¬ Copy.Placement {moved with memcpyImpl := moved.memcpyImpl + 2} := by
  intro h
  have ht := h.target
  revert ht
  decide +kernel

example : ¬ KernelLayout.Valid {moved with stackBottom := moved.bootL2} := by
  intro h
  have ht := h.tables
  revert ht
  decide +kernel

example : ¬ KernelLayout.Valid {moved with bssStart := moved.bssStart + 1} := by
  intro h
  have ht := h.aligned
  revert ht
  decide +kernel

/-- Move the linked code, its PC-relative targets, and the stack.
The copied instruction rows are unchanged in this fixture. -/
private def rebased : KernelLayout :=
  { KA.linked with
    stackTop := KA.stackTop - 0x100
    high := KA.bsp_boot_virt + 0x1000
    bssLoop := KA.bsp_zero_bss_loop + 0x1000
    bssExit := KA.bsp_zero_bss_end + 0x1000
    bssStart := KA.bssStart + 0x1000
    bssEnd := KA.bssEnd + 0x1000
    cpuLocal := KA.cpuLocal + 0x1000
    deviceTree := KA.deviceTree + 0x1000
    earlyInfo := KA.earlyInfo + 0x1000
    riscvBoot := KA.riscv_boot + 0x1000 }

private theorem links : Bss.Links rebased := by
  constructor
  · exact ⟨by constructor <;> decide +kernel, rfl⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · decide +kernel
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · constructor <;> decide +kernel
  · decide +kernel

private def relocated : KernelInit.Layout :=
  ⟨rebased, KA.startKernel + 0x1000, KA.ostdInit + 0x1000, KA.extensionInit + 0x1000⟩

private theorem relocatedCalls : KernelInit.Placement relocated := by
  constructor
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  all_goals decide +kernel

example : ¬ Bss.Links {rebased with cpuLocal := rebased.cpuLocal + 8} := by
  intro h
  have ht := h.gp.linked
  revert ht
  decide +kernel

example : ¬ KernelInit.Placement {relocated with startKernel := relocated.startKernel + 4} := by
  intro h
  have ht := h.boot.linked
  revert ht
  decide +kernel

private def cpuPC := relocated.ostdInit + 0x90
private def cpuSlot := KA.currentCpu + 0x1000

private theorem cpuPlaced : CpuLocal.Placement cpuPC rebased.cpuLocal cpuSlot :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

example : ¬ CpuLocal.Placement cpuPC rebased.cpuLocal KA.currentCpu := by
  intro h
  have ht := h.idSlot
  revert ht
  decide +kernel

example (r : RegMap) :
    (CpuLocal.atStore (Bss.rustState rebased r) rebased.cpuLocal cpuSlot).get 10 = cpuSlot := by
  change CpuLocal.address ((Bss.rustState rebased r).get 3) rebased.cpuLocal cpuSlot = _
  rw [CpuLocal.established, CpuLocal.primary]

/-- Keep one caller and change both relocation fields. The second JALR
has a signed low displacement of -1 and clears bit zero. -/
private def calls : Binary.Snapshot :=
  [⟨0x100, 16, 0xfff080e700002097000080e700001097⟩]

private def oldPair : Call.Pair :=
  ⟨rv_row% calls [0x100], rv_row% calls [0x104]⟩

private def newPair : Call.Pair :=
  ⟨rv_row% calls [0x108], rv_row% calls [0x10c]⟩

example : Call.target oldPair cpuPC = cpuPC + 0x1000 ∧
    Call.target newPair cpuPC ≠ cpuPC + 0x1000 := by decide +kernel

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

include hc

example : Copy.MemcpyAt (GF := GF) moved cpu c :=
  Copy.memcpy_at cpu hc movedCopy

example (r : RegMap) (bytes : Nat → BitVec 8) :
    path (GF := GF) cpu c moved.bssLoop
      iprop(gprFile cpu (Bss.cursor moved r moved.bssStart) ∗
        Bss.region (moved.phys moved.bssStart) bytes moved.bssSize)
      (Bss.loopAt moved.bssLoop) moved.bssExit
      iprop(gprFile cpu (Bss.cursor moved r moved.bssEnd) ∗
        Bss.region (moved.phys moved.bssStart) (fun _ => 0) moved.bssSize) :=
  Bss.Placement.allBytes cpu hc r movedBss bytes

example (r : RegMap) (n : Nat) (a : Addr) (xs : Early.Bytes)
    (hd : Copy.Range a (24 + 24 * n)) (he : a.toNat + (24 + 24 * n) = (r.get 11).toNat) :
    path (GF := GF) cpu c (moved.parseRegions + 0x40)
      iprop(gprFile cpu (r.set 10 a) ∗ Early.block (phys a) (24 + 24 * n) xs)
      (Regions.Fill.rowsAt moved.parseRegions) (moved.parseRegions + 0x52)
      iprop(gprFile cpu (r.set 10 (r.get 11)) ∗
        Early.block (phys a) (24 + 24 * n) (Regions.Fill.filled xs)) :=
  Regions.Fill.loop ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ r cpu hc n a xs hd he

example (r : RegMap) (h : r.get 5 = AddressPair.intermediate Bss.startPair rebased.high)
    (bytes : Nat → BitVec 8) :
    path (GF := GF) cpu c (rebased.high + 4)
      iprop(gprFile cpu r ∗ Bss.region (rebased.phys rebased.bssStart) bytes rebased.bssSize)
      (Bss.rowsAt rebased) rebased.riscvBoot
      iprop(gprFile cpu (Bss.rustState rebased r) ∗
        Bss.region (rebased.phys rebased.bssStart) (fun _ => 0) rebased.bssSize) :=
  Bss.Links.toRust cpu hc links r h bytes

example (r : RegMap) (hs : r.get 2 = relocated.kernel.highStack - 0x80)
    (x y z : Early.Bytes) :
    path (GF := GF) cpu c relocated.caller
      iprop(gprFile cpu r ∗ KernelInit.stack relocated x y z)
      (KernelInit.rows relocated) (relocated.extensionInit + 0x38)
      iprop(gprFile cpu (KernelInit.thirdRegs relocated r) ∗
        KernelInit.stack relocated (KernelInit.store1 relocated r x)
          (KernelInit.store2 relocated r y) (KernelInit.store3 relocated r z)) :=
  KernelInit.enterAt cpu hc relocatedCalls r hs x y z

example (r : RegMap) :
    path (GF := GF) cpu c (KA.commandLine + 0x1000) (gprFile cpu r)
      (Logger.callbackRows (KA.commandLine + 0x1000)) (jumpPc (r.get 1))
      (gprFile cpu (Logger.parsed r)) :=
  Logger.callback cpu hc r ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

example (r : RegMap) :
    path (GF := GF) cpu c cpuPC (gprFile cpu r) (CpuLocal.addressAt cpuPC) (cpuPC + 22)
      (gprFile cpu (CpuLocal.atStore r rebased.cpuLocal cpuSlot)) :=
  CpuLocal.locate cpu hc r cpuPlaced

example (r : RegMap) :
    path (GF := GF) cpu c cpuPC (gprFile cpu r) (Call.rows newPair cpuPC) (cpuPC + 0x1ffe)
      (gprFile cpu (r.set 1 (cpuPC + 8))) :=
  Call.invoke cpu hc r (p := newPair) ⟨rfl,rfl,rfl,rfl⟩
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

end Relink

end Tests.M0
