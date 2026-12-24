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

end Tests.M0
