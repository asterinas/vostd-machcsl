import M0.Runtime.Format.Dots

/-! Range::fmt selects lower hex again and tail-calls the same function
for the exclusive limit. This time the return address is that of the
recursive formatter, and the digit buffer reuses the released Range frame. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

structure RangeSaved (st : Bytes) : Prop extends LiveFields st where
  ra : read st 0x3c98 8 = KA.fmtWrite+0x15a
  s0 : read st 0x3c90 8 = Metadata.argArray
  s1 : read st 0x3c88 8 = vtable

variable {u : RegMap} {st xs : Bytes} {m : Memory} {b : BootConfig}

theorem savedRange (st : Bytes) : RangeSaved (rangeStack st) := by
  refine ⟨rangeFields st,?_,?_,?_⟩
  · rw [rangeStack,Node.read_other _ _ _ _ (by decide),Node.read_other _ _ _ _ (by decide),
      Node.read_write]
  · rw [rangeStack,Node.read_other _ _ _ _ (by decide),Node.read_write]
  · rw [rangeStack,Node.read_write]

theorem RangeSaved.keep (h : RangeSaved st) (eq : ∀ j, 0x3c80 ≤ j → xs j = st j) :
    RangeSaved xs := by
  have same (i : Nat) (hi : 0x3c80 ≤ i) : read xs i 8 = read st i 8 :=
    Allocation.read_ext _ _ _ _ (fun _ _ => eq _ (by omega))
  exact ⟨h.toLiveFields.keep (fun j hj => eq j (by omega)),(same _ (by decide)).trans h.ra,
    (same _ (by decide)).trans h.s0,(same _ (by decide)).trans h.s1⟩

def canonical (u : RegMap) :=
  (((u.set 10 0).set 2 rangeSP).set 8 innerSP).set 9 metaSP

theorem canonical_eq (caller : RangeCaller u) : canonical u = u := by
  unfold canonical
  rw [← caller.ok,← caller.sp,← caller.fmt,← caller.arg]
  change (((u.set 10 (u 10)).set 2 (u 2)).set 8 (u 8)).set 9 (u 9) = u
  rw [RegMap.set_self,RegMap.set_self,RegMap.set_self,RegMap.set_self]

def endRegs (u : RegMap) :=
  let q := (((canonical u).set 11 0x62000020).set 12 (0x62000020#64 <<< 38)).set 10 (metaSP+8)
  let q := (((q.set 11 innerSP).set 1 (KA.fmtWrite+0x15a)).set 8 Metadata.argArray).set 9 vtable
  (q.set 2 innerSP).set 6 (rangePC+0x94+0x10000)

theorem endRun (caller : RangeCaller u) (saved : RangeSaved st) :
    Early.run dotsReturn (frame u st m) toRangeEnd Allocation.imageBank =
      some (hexPC,frame (endRegs u) st m) := by
  conv => lhs; arg 2; arg 1; rw [← canonical_eq caller]
  dsimp only [toRangeEnd,List.cons_append,List.nil_append]
  rw [Node.branch .BEQ 10 0 14 true (rangePC+0x64) (by kernel_rfl),
      load .lw 11 8 16 (innerSP+16) (rangePC+0x66) (stackWord _ saved.flags),
      Node.core (rangePC+0x6a) 12 (0x62000020#64 <<< 38),
      Node.core (rangePC+0x6e) 10 (metaSP+8),
      Node.branch .BLT 12 0 28 true (rangePC+0x8a) (by kernel_rfl),
      Node.core (rangePC+0x8c) 11 innerSP,
      load .ld 1 2 24 (rangeSP+24) (rangePC+0x8e) (stackWord _ saved.ra),
      load .ld 8 2 16 (rangeSP+16) (rangePC+0x90) (stackWord _ saved.s0),
      load .ld 9 2 8 (rangeSP+8) (rangePC+0x92) (stackWord _ saved.s1)]
  show Early.run _ _ _ _ = some _
  kernel_rfl

def endDigits (b : BootConfig) (u : RegMap) :=
  ((((endRegs u).set 2 rangeSP).set 16 innerSP).set 15 0).set 10 b.limit

theorem limitRun (u : RegMap) (stack : Report.Stack b (Node.Cpus.memory xs m))
    (hi : ∀ j, 0x3d80 ≤ j → st j = xs j) :
    Early.run hexPC (frame (endRegs u) st m) hexEntry Allocation.imageBank =
      some (digitsPC,frame (endDigits b u) (endFrame.saved st) m) := by
  have above (j : Nat) (hj : 0x3d80 ≤ j) : endFrame.saved st j = xs j := by
    change write st 0x3c98 8 (KA.fmtWrite+0x15a) j = _
    rw [write,ite_eq_right (by omega),hi _ hj]
  have word : Report.Word (Node.Cpus.memory (endFrame.saved st) m) (physical (metaSP+8)) 8
      b.limit := keepStack stack.2.1 above
  unfold hexEntry
  rw [Node.core (hexPC+2) 2 rangeSP,save rangeSP 1 24 (hexPC+4) 0x3c98,
      Node.core (hexPC+6) 16 innerSP,Node.core (hexPC+8) 15 0]
  change Early.run (hexPC+8) (frame ((((endRegs u).set 2 rangeSP).set 16 innerSP).set 15 0)
    (endFrame.saved st) m) _ _ = _
  rw [load .ld 10 10 0 (metaSP+8) digitsPC word]
  rfl

end M0.Runtime.Format.Console
