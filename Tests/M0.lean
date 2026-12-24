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

end Tests.M0
