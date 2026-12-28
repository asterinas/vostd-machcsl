import M0.Runtime.TailMemoryCache

/-! Regression tests for the sparse byte overlay used by long boot runs. -/

namespace Tests.M0.Cache
open MachCSL LeanRV64D _root_.M0 M0.Runtime.Replay.Cached

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def base : Early.Span := ⟨100, 8, fun j => BitVec.ofNat 8 j⟩
private def initial := [Span.ofSpan base]
private def first := (store 102 4 0x98765432 initial).getD []
private def second := (store 105 2 0xbeef first).getD []

/-- Only overwritten bytes change. The next store overlaps one byte of
the previous store and one byte from the original span. -/
theorem overlappingWrites :
    read 100 8 initial = some 0x0706050403020100 ∧
    read 100 8 first = some 0x0706987654320100 ∧
    read 100 8 second = some 0x07beef7654320100 ∧
    read 104 2 second = some 0xef76 := by decide +kernel

private def adjacent := second ++ [Span.ofSpan {base with base := 108}]

/-- An access must fit in one span even when the next span is contiguous. -/
theorem bounds :
    read 99 1 adjacent = none ∧
    (store 99 1 7 adjacent).isNone = true ∧
    read 107 2 adjacent = none ∧
    (store 107 2 7 adjacent).isNone = true ∧
    read 108 8 adjacent = some 0x0706050403020100 ∧
    read 116 1 adjacent = none := by decide +kernel

private def regs : RegMap := fun i => if i == 1 then 0xffffffff80200000 else 0x80
private def start : State := ⟨regs, [Span.ofSpan {base with base := 0x80200000}]⟩

private def access (s : State) (op : Early.Act) :=
  act 0xffffffff80200010 0xffffffff80200014 s op bootMachine.ram

/-- At instruction level a byte store feeds both a sign-extending load
and a full doubleword load. Unaligned loads still fail. -/
theorem storeLoad :
    (match access start (.store .sb 1 2 7) with
     | none => false
     | some (_, t) =>
       (access t (.load .lb 3 1 7)).map (fun q => q.2.regs.get 3) == some 0xffffffffffffff80 &&
       (access t (.load .ld 3 1 0)).map (fun q => q.2.regs.get 3) == some 0x8006050403020100 &&
       (access t (.load .lw 3 1 1)).isNone) = true := by decide +kernel

end Tests.M0.Cache
