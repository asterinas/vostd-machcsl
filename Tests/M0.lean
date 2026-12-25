import MachCSL.Tactic.Elf
import M0

/-! Small loader fixtures for machines without a local Asterinas checkout.
The real linked ELF is checked separately by tools/verify_m0.lean. -/

namespace Tests.M0
open _root_.M0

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
    (Mapped.executor cpu c hc).Proves 0xffffffff80258bd2 ⟨r.set 13 0, xs⟩ Rust.PostFdt.test2Rows
      0xffffffff80258c22 ⟨(r.set 13 0).set 14 0, xs⟩ := by
  machine_step
  symexec_until 0xffffffff80258c22

/-- With a nonzero low byte, stop before C.BEQZ and prove fall-through. -/
example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (c : MConf) (hc : Mapped.Config (GF := GF) c) (r : RegMap) (xs : Block.Slots) :
    (Mapped.executor cpu c hc).Proves 0xffffffff80258bd2 ⟨r.set 13 1, xs⟩ Rust.PostFdt.test2Rows
      0xffffffff80258bd8 ⟨(r.set 13 1).set 14 1, xs⟩ := by
  fail_if_success symexec_until 0xffffffff80258c22
  symexec_until 0xffffffff80258bd6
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
example : Bare.checks 0x80200012 (zeroRegs.set 6 1)
    [Bare.base 0x0e031263 (.branch .BNE 6 0 0xe4)] = false := by decide +kernel

/-- A store with the same encoding but an unaligned target is rejected. -/
example : Bare.checks 0x8020003a (zeroRegs.set 28 0x8028b381)
    [Bare.base 0x006e3023 (.sd 28 6)] = false := by decide +kernel

/-- The symbolic exit preserves both SBI arguments for any input file. -/
example (r : RegMap) :
    (finalRegs r).get 10 = r.get 10 ∧ (finalRegs r).get 11 = r.get 11 ∧
    (finalRegs r).get 2 = 0xffffffff80245000 ∧ (finalRegs r).get 5 = 0xffffffff8028c1a2 := by
  simp +decide [finalRegs, Switch.jumpRegs, Bare.fenceRegs, RegMap.get, RegMap.set, highPC, KA.bsp_boot_virt]

end BootBlock

section HighMapping

open MachCSL LeanRV64D LeanRV64D.Functions

private def vpn := PagingMode.sv48.vpnOf highPC
private def aliasVpn := PagingMode.sv48.vpnOf (highPC + 0x40000)
private def nextVpn := PagingMode.sv48.vpnOf (highPC + 0x1000)
private def entry := pageEntry 1 vpn (pagePpn 1 0x80200 vpn) (bootLeaf 0x80200) 0x80204008

/-- A translation 64 pages ahead hits the same slot with a different
physical address. The immediately adjacent page uses a different slot. -/
example : tlbHash vpn = tlbHash aliasVpn ∧ tlbHash vpn ≠ tlbHash nextVpn ∧
    match_TLB_Entry entry 0 0 (BitVec.signExtend 47 aliasVpn) .S_Stage = true ∧
    tlb_get_ppn PagingMode.sv48.width entry aliasVpn = 0x8029e := by decide +kernel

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
    bootTlbOk 1 filled aliasVpn 0x80200 0x80204008 ∧
    bootTlbOk 1 filled nextVpn 0x80200 0x80204008 := by
  have hf := (h.high 0x80204008).fill
  exact ⟨hf _ same_alias, hf _ same_next⟩

example {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (dq : Iris.DFrac) (c : MConf)
    (hok : PagingMode.sv48.SConfKpt (GF := GF) c 0x80201 false) :
    transSpecX cpu c (highPage (GF := GF) cpu dq) (highPC + 0x40000) (highPA + 0x40000) := by
  have ht := high_translation cpu dq c hok (highPC + 0x40000)
    (by unfold PagingMode.canonical; decide +kernel) same_alias
  rw [show paOf (pagePpn 1 0x80200 (PagingMode.sv48.vpnOf (highPC + 0x40000))) (highPC + 0x40000) =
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
example : ¬ Copy.Range 0xffffffff80241e81 8 := by decide +kernel
example : Early.legal 0xffff800087fffff8 8 = true := by decide +kernel
example : Early.legal 0xffff800088000000 8 = false := by decide +kernel
example : Early.legal 0xffffffff80241e81 8 = false := by decide +kernel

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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
example : let pcs := regionPCs ++ Publish.rows.map Prod.fst
    pcs.length = 1677 ∧ pcs.Nodup := by
  intro pcs
  exact ⟨by decide +kernel, (Early.fresh_sound 0 _ (by decide +kernel)).1⟩

end DeviceTree

end Tests.M0
