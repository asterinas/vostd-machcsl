import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.Format.Dots

/-! Range::fmt selects lower hex again and tail-calls the same function
for the exclusive limit. This time the return address is that of the
recursive formatter, and the digit buffer reuses the released Range frame. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

structure RangeSaved (st : Bytes) (d : LogSite := .metadata) : Prop extends LiveFields st d where
  ra : read st (d.top - 0xe8) 8 = (rv_pc% KA.fmtWrite [124])
  s0 : read st (d.top - 0xf0) 8 = d.array
  s1 : read st (d.top - 0xf8) 8 = vtable

variable {u : RegMap} {st xs : Bytes} {m : Memory} {b : BootConfig}

theorem savedRange (st : Bytes) (d : LogSite := .metadata) : RangeSaved (rangeStack st d) d := by
  refine ⟨rangeFields d st,?_,?_,?_⟩
  · rw [rangeStack,Node.read_other _ _ _ _ (by cases d <;> decide +kernel),Node.read_other _ _ _ _ (by cases d <;> decide +kernel),
      Node.read_write]
  · rw [rangeStack,Node.read_other _ _ _ _ (by cases d <;> decide +kernel),Node.read_write]
  · rw [rangeStack,Node.read_write]

theorem RangeSaved.keep {d : LogSite} (h : RangeSaved st d) (eq : ∀ j, (d.top - 0x100) ≤ j → xs j = st j) :
    RangeSaved xs d := by
  have same (i : Nat) (hi : (d.top - 0x100) ≤ i) : read xs i 8 = read st i 8 :=
    Allocation.read_ext _ _ _ _ (fun _ _ => eq _ (by omega))
  exact ⟨h.toLiveFields.keep (fun j hj => eq j (by omega)),(same _ (by cases d <;> decide +kernel)).trans h.ra,
    (same _ (by cases d <;> decide +kernel)).trans h.s0,(same _ (by cases d <;> decide +kernel)).trans h.s1⟩

def canonical (u : RegMap) (d : LogSite := .metadata) :=
  (((u.set 10 0).set 2 (rangeSP d)).set 8 (innerSP d)).set 9 (rangeAddr d)

theorem canonical_eq {d : LogSite} (caller : RangeCaller u d) : canonical u d = u := by
  unfold canonical
  rw [← caller.ok,← caller.sp,← caller.fmt,← caller.arg]
  change (((u.set 10 (u 10)).set 2 (u 2)).set 8 (u 8)).set 9 (u 9) = u
  rw [RegMap.set_self,RegMap.set_self,RegMap.set_self,RegMap.set_self]

def endRegs (u : RegMap) (d : LogSite := .metadata) :=
  let q := (((canonical u d).set 11 0x62000020).set 12 (0x62000020#64 <<< 38)).set 10 ((rangeAddr d)+8)
  let q := (((q.set 11 (innerSP d)).set 1 (rv_pc% KA.fmtWrite [124])).set 8 d.array).set 9 vtable
  (q.set 2 (innerSP d)).set 6 (PcRel.upper (rv_next% rangePC [57]) hexPC)

theorem endRun {d : LogSite} (caller : RangeCaller u d) (saved : RangeSaved st d) :
    Early.run dotsReturn (frame u st m) toRangeEnd Allocation.imageBank =
      some (hexPC,frame (endRegs u d) st m) := by
  conv => lhs; arg 2; arg 1; rw [← canonical_eq caller]
  dsimp only [toRangeEnd,List.cons_append,List.nil_append]
  rw [Node.branch .BEQ 10 0 14 true (rv_next% rangePC [39]) (by kernel_rfl),
      load .lw 11 8 16 ((innerSP d)+16) (rv_next% rangePC [40]) (stackWord _ saved.flags),
      Node.core (rv_next% rangePC [41]) 12 (0x62000020#64 <<< 38),
      Node.core (rv_next% rangePC [42]) 10 ((rangeAddr d)+8) (ok := by intro; cases d <;> kernel_rfl),
      Node.branch .BLT 12 0 28 true (rv_next% rangePC [52]) (by kernel_rfl),
      Node.core (rv_next% rangePC [53]) 11 (innerSP d) (ok := by intro; cases d <;> kernel_rfl),
      load .ld 1 2 24 ((rangeSP d)+24) (rv_next% rangePC [54]) (stackWord _ saved.ra),
      load .ld 8 2 16 ((rangeSP d)+16) (rv_next% rangePC [55]) (stackWord _ saved.s0),
      load .ld 9 2 8 ((rangeSP d)+8) (rv_next% rangePC [56]) (stackWord _ saved.s1)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

def lastDigits (d : LogSite) (hi : PAddr) (u : RegMap) :=
  ((((endRegs u d).set 2 (rangeSP d)).set 16 (innerSP d)).set 15 0).set 10 hi

theorem lastRun (d : LogSite) {value : PAddr} (u : RegMap)
    (word : Report.Word (Node.Cpus.memory xs m) (physical ((rangeAddr d)+8)) 8 value)
    (hi : ∀ j, d.top ≤ j → st j = xs j) :
    Early.run hexPC (frame (endRegs u d) st m) hexEntry Allocation.imageBank =
      some (digitsPC,frame (lastDigits d value u) ((endAt d).saved st) m) := by
  have above (j : Nat) (hj : d.top ≤ j) : (endAt d).saved st j = xs j := by
    have ample : 0xe8 ≤ d.top := by cases d <;> decide +kernel
    change write st (d.top - 0xe8) 8 (rv_pc% KA.fmtWrite [124]) j = _
    rw [write,ite_eq_right (by omega),hi _ hj]
  have word : Report.Word (Node.Cpus.memory ((endAt d).saved st) m) (physical ((rangeAddr d)+8)) 8
      value := keepStackAt d word above
  unfold hexEntry
  rw [Node.core (rv_next% hexPC [1]) 2 (rangeSP d) (ok := by intro; cases d <;> kernel_rfl),save (rangeSP d) 1 24 (rv_next% hexPC [2]) (d.top - 0xe8),
      Node.core (rv_next% hexPC [3]) 16 (innerSP d) (ok := by intro; cases d <;> kernel_rfl),Node.core (rv_next% hexPC [4]) 15 0]
  change Early.run (rv_next% hexPC [4]) (frame ((((endRegs u d).set 2 (rangeSP d)).set 16 (innerSP d)).set 15 0)
    ((endAt d).saved st) m) _ _ = _
  rw [load .ld 10 10 0 ((rangeAddr d)+8) digitsPC word]
  rfl

def endDigits (b : BootConfig) (u : RegMap) := lastDigits .metadata b.limit u

theorem limitRun (u : RegMap) (stack : Report.Stack b (Node.Cpus.memory xs m))
    (hi : ∀ j, 0x3d80 ≤ j → st j = xs j) :
    Early.run hexPC (frame (endRegs u) st m) hexEntry Allocation.imageBank =
      some (digitsPC,frame (endDigits b u) (endFrame.saved st) m) :=
  lastRun .metadata u stack.2.1 hi

end M0.Runtime.Format.Console
