import Verification.M0.Image
import M0.Certificates.Family.Queries.Segments.Link
import Verification.M0.Fixtures

/-! Exercise local lookup boundaries on real DTB names. A nonzero
padding count and an already-consumed prefix concern the loop's
registers only. None of the fixtures supplies a launch certificate. -/
namespace M0.ByteScanChecks
open MachCSL M0.Runtime M0.Runtime.Reloc Family Queries ByteScan M0.ConfigChecks
open M0.Artifact (image)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

local instance : Stack.Window := Stack.Window.deep
private def data := Discover.data image dt1
private def base : Model := ⟨Regs.init,[]⟩

private def step (l : Loop) (pos used total : Nat) (mask := scanMask dt1) :=
  let start := l.frame .tree base pos used total (.lit 33)
  (ByteScan.rule mask data).apply l.start start

private def result (l : Loop) (pos used total : Nat) :=
  (step l pos used total).map fun (n,q) =>
    (n,q.pc,q.model.regs.get l.cursor,q.model.regs.get l.counter,q.model.regs.get l.dst)

-- The name "cpu@0" is visited both by a recursive skip and a child query.
example : result .skip 628 0 32 =
    some (11,Loop.skip.hit,.ptr 633,.lit (-5),.lit 0) := by kernel_rfl
example : result (.child 8) 630 2 32 =
    some (7,(Loop.child 8).hit,.ptr 633,.lit (-5),.lit 0) := by kernel_rfl
example : result .stem 628 0 5 =
    some (7,Loop.stem.hit,.ptr 631,.lit (-3),.lit 64) := by kernel_rfl

-- The CStr helper has consumed the first byte of "cpu@0".
-- The base pointer does not change and its counter is positive.
example : result .indexed 629 1 32 =
    some (9,Loop.indexed.hit,.ptr 628,.lit 5,.lit 0) := by kernel_rfl
example : result .indexed 628 0 3 =
    some (6,Loop.indexed.miss,.ptr 628,.lit 3,.lit 117) := by kernel_rfl

-- The UTF-8 tail uses a signed load. ASCII NUL counts as a byte.
-- The first byte of the FDT magic has its high bit set.
example : result .tail 630 2 6 =
    some (8,Loop.tail.miss,.ptr 634,.lit (-6),.lit 0) := by kernel_rfl
example : result .tail 0 0 4 =
    some (1,Loop.tail.hit,.ptr 0,.lit 0,.lit (-48)) := by kernel_rfl

-- The short path splitter receives its delimiter from the iterator.
example : result (.split 64) 628 0 5 =
    some (7,(Loop.split 64).hit,.ptr 631,.lit (-3),.lit 64) := by kernel_rfl
example : result (.split 117) 629 1 5 =
    some (3,(Loop.split 117).hit,.ptr 630,.lit (-2),.lit 117) := by kernel_rfl
example : result (.split 47) 628 0 5 =
    some (10,(Loop.split 47).miss,.ptr 633,.lit (-5),.lit 48) := by kernel_rfl

-- The six-byte name "chosen" has no unit address. Keep the last byte
-- and stop before the fall-through jump.
example : result .stem 1412 0 6 =
    some (12,Loop.stem.miss,.ptr 1418,.lit (-6),.lit 110) := by kernel_rfl
example : result (.child 8) 1412 0 6 =
    some (12,(Loop.child 8).miss,.ptr 1418,.lit (-6),.lit 8) := by kernel_rfl

-- Zero remaining bytes, out-of-file bounds or a guarded load all miss
-- the optimization. Bytes beyond a successful comparison can vary.
example : (step .skip 628 4 4).isSome = false := by kernel_rfl
example : (step .skip 628 0 dt1.size).isSome = false := by kernel_rfl
example : (step .skip 628 0 32 ⟨⟨633,1⟩,[]⟩).isSome = false := by kernel_rfl
example : (step .skip 628 0 32 ⟨⟨634,1⟩,[]⟩).isSome = true := by kernel_rfl

-- A cut after the fourth byte load is before the counter update.
-- It cannot jump past the NUL, even if the complete scan is known.
example : let s := Loop.skip.frame .tree base 628 0 32 (.lit 33)
    ((Segments.advance (ByteScan.rule (scanMask dt1) data) (Cut.freeze Loop.skip.start s) 7).map fun q =>
      (q.pc,q.model.regs.get 12,q.model.regs.get 11,q.model.regs.get 13)) =
    some (Loop.skip.next,.ptr 631,.lit (-3),.lit 64) := by dsimp only; kernel_rfl

-- The short-name unit-address test receives a read-only ELF query.
-- A literal stack address is outside this contract.
private def absolute (addr : PAddr) :=
  let l := Loop.stem
  let s := l.frame .image base addr.toNat 0 6 (.lit 0)
  (ByteScan.rule (scanMask dt1) data).apply l.start s

example : (absolute (Find.keyVA + 1)).map (fun (n,q) =>
    (n,q.pc,q.model.regs.get 14, q.model.regs.get 15)) =
    some (12,Loop.stem.miss,.lit (Find.keyVA + 7),.lit 110) := by kernel_rfl
example : (absolute (Stack.addr 16)).isSome = false := by kernel_rfl

-- "chosen" matches the read-only query; a cut at the first byte of
-- the loop omits exactly the entry test. The mismatch "cpu@0" differs
-- on byte two, so a mask over byte three must not block the result.
private def node (j : Nat) : ByteCompare.Input := ⟨.tree,j⟩
private def literalKey : ByteCompare.Input := ⟨.image,(Find.keyVA+1).toNat⟩

private def compareAt (p q : ByteCompare.Input) (len : Nat) (mask := scanMask dt1)
    (pc := KA.memcmp) :=
  let s := ByteCompare.frame (ByteCompare.pair base 33 55) p q len Loop.skip.start
  ((Segments.bytes mask data).apply pc s).map fun (n,t) =>
    (n,t.pc,t.model.regs.get 10,t.model.regs.get 11,t.model.regs.get 12,
      t.model.regs.get 13,t.model.regs.get 14)

example : compareAt (node 1412) literalKey 6 =
    some (14,Loop.skip.start,.lit 0,.lit (Find.keyVA+7),.lit 0,.lit 110,.lit 110) := by kernel_rfl
example : compareAt literalKey (node 1412) 6 (pc := Allocation.Processors.Compare.pc) =
    some (13,Loop.skip.start,.lit 0,.ptr 1418,.lit 0,.lit 110,.lit 110) := by kernel_rfl
example : compareAt (node 628) literalKey 5 ⟨⟨630,1⟩,[]⟩ =
    some (5,Loop.skip.start,.lit 8,.lit (Find.keyVA+2),.lit 4,.lit 112,.lit 104) := by kernel_rfl
example : compareAt literalKey (node 628) 5 ⟨⟨630,1⟩,[]⟩ =
    some (5,Loop.skip.start,.lit (-8),.ptr 629,.lit 4,.lit 104,.lit 112) := by kernel_rfl
example : (compareAt (node 628) literalKey 5 ⟨⟨629,1⟩,[]⟩).isSome = false := by kernel_rfl
example : (compareAt literalKey (node 628) 5 ⟨⟨629,1⟩,[]⟩).isSome = false := by kernel_rfl
example : compareAt (node 628) (node 1412) 0 =
    some (2,Loop.skip.start,.lit 0,.ptr 1412,.lit 0,.lit 33,.lit 55) := by kernel_rfl
example : (compareAt (node 628) ⟨.image,(Stack.addr 16).toNat⟩ 5).isSome = false := by kernel_rfl

-- ISA key-length filtering accepts an arbitrary row count, stops
-- before the first candidate and never skips a missing length word.
private def filterISA (len left fuel : Nat) :=
  let s : Model := ⟨Regs.init,[⟨8,8,.lit 3⟩,⟨40,8,.lit 5⟩]⟩
  let t := ISARecords.frame s (Ascii.idx len) (Stack.addr 16) (Ascii.idx left) (.lit 0)
  ((ISARecords.rule (scanMask dt1) data fuel).apply ISARecords.start t).map fun (n,q) =>
    (n,q.pc,q.model.regs.get 23,q.model.regs.get 24,q.model.regs.get 10)

example : filterISA 5 96 3 =
    some (3,ISARecords.comparePC,.lit (Stack.addr 48),.lit 64,.lit 5) := by kernel_rfl
example : filterISA 8 64 3 =
    some (4,ISARecords.exhausted,.lit (Stack.addr 80),.lit 0,.lit 5) := by kernel_rfl
example : filterISA 8 96 1 =
    some (2,ISARecords.start,.lit (Stack.addr 48),.lit 64,.lit 3) := by kernel_rfl
example : (filterISA 8 96 3).isSome = false := by kernel_rfl

-- A nonzero index can stop exactly at the end or encounter the
-- aligned byte. The UTF-8 head and tail both retain a signed byte.
private def prefixScan (pos len used : Nat) (mask := scanMask dt1) :=
  let p : ByteLead.Slice := ⟨.tree,pos,len,Ascii.delta (Ascii.idx pos)⟩
  let t := p.frame base used (.lit 0)
  ((Segments.bytes mask data).apply Ascii.leadPC t).map fun (n,q) =>
    (n,q.pc,q.model.regs.get 13,q.model.regs.get 18)

example : prefixScan 628 6 0 = some (14,Ascii.choosePC,.lit 4,.lit 0) := by kernel_rfl
example : prefixScan 628 4 2 = some (6,Ascii.resultPC,.lit 4,.lit 1) := by kernel_rfl
example : prefixScan 0 4 0 = some (1,ByteLead.nonAscii,.lit 0,.lit (-48)) := by kernel_rfl
example : (prefixScan 628 6 2 ⟨⟨632,1⟩,[]⟩).isSome = false := by kernel_rfl
example : (prefixScan 628 6 2 ⟨⟨633,1⟩,[]⟩).isSome = true := by kernel_rfl

run_cmd do
  let allowed ← Lean.collectAxioms ``Family.advance
  for name in [``ByteScan.run,``ByteScan.sound,``ByteCompare.run,``ByteCompare.sound,
      ``ISARecords.run,``ISARecords.sound,``ByteLead.run,``ByteLead.sound,``Segments.advance_eq] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.ByteScanChecks
