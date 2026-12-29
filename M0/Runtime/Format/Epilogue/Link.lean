import M0.Runtime.Format.Epilogue.Proof
import M0.Runtime.Format.RangePoint

/-! Use the saved words in the original stack, including the intervening
nested calls, to discharge both instances of the formatter epilogue. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped M0.FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

variable {d : LogSite} {base limit : PAddr} {b : BootConfig} {r u : RegMap} {w : PAddr} {xs ys : Bytes} {img : Image}
  {rest : Memory}

private theorem outerPreserved (d : LogFrame) (r : RegMap) (w : PAddr) (xs : Bytes) (j : Nat)
    (lo : (d.top - 0x58) ≤ j) : childStack r w xs d j = spill r xs d j := by
  have ample : 0x108 ≤ d.top := by cases d <;> decide +kernel
  have fmt (st : Bytes) : formatter st d j = st j := by
    unfold formatter
    repeat' rw [write,ite_eq_right (by omega)]
  have push (q : RegMap) (st : Bytes) : pushed q st d j = st j :=
    (Spill.outside (top := d.top) q _ padSaved 14 j (by cases d <;> decide +kernel) (.inr (by omega))).trans (fmt _)
  unfold childStack stored buffer
  rw [fmt,push,push]

theorem savedOuter {d : LogFrame}
    (stack : ∀ j, d.top - 0x58 ≤ j → ys j = childStack r w xs d j) :
    SavedAt ys r Layer.outer.first d := by
  have ample : 0x108 ≤ d.top := by cases d <;> decide +kernel
  intro j hj
  change j < 11 at hj
  change read ys (Spill.slot d.top (0+j)) 8 = _
  rw [Nat.zero_add]
  refine Eq.trans (Allocation.read_ext ys (spill r xs d) _ _ ?_) (saved_word _ _ j hj d)
  intro a ha
  have lo : (d.top - 0x58) ≤ Spill.slot d.top j + a := by unfold Spill.slot; omega
  exact (stack _ lo).trans (outerPreserved d _ _ _ _ lo)

theorem savedFrames (h : RangeResultAt d base limit r (childBytes r w xs d) u ys) :
    SavedAt ys (childRegs r w xs d) Layer.inner.first d ∧ SavedAt ys r Layer.outer.first d := by
  have ample : 0x108 ≤ d.frame.top := by cases d <;> decide +kernel
  constructor
  · intro j hj
    refine Eq.trans (Allocation.read_ext ys (childBytes r w xs d) _ _ ?_)
      (Spill.restore (top := d.top) _ _ saved 14 j (by cases d <;> decide +kernel) hj)
    intro a ha
    change j < 11 at hj
    apply h.stack
    change (d.frame.top - 0xc8) ≤ Spill.slot d.frame.top (14+j) + a
    unfold Spill.slot
    omega
  · apply savedOuter (w := w)
    intro j hj
    refine Eq.trans (h.stack j ?_) ?_
    · change d.frame.top - 0xc8 ≤ j
      omega
    unfold childBytes innerSaved Layer.spill
    exact Spill.outside _ _ _ 14 _ (by cases d <;> decide +kernel) (Or.inr (by omega))

def toRestore (q : RegMap) (d : LogSite := .metadata) :=
  (((q.set 23 1).set 20 0).set 12 (tagAt d+5))

private theorem innerEnd (h : RangeResultAt d base limit r (childBytes r w xs d) u ys)
    (data : EndBytes img d) (ro : ReadOnly img (Node.Cpus.memory ys rest)) :
    Early.run (KA.fmtWrite+0x15a) (frame u ys rest) innerDone Allocation.imageBank =
      some (successPC,frame (toRestore u d) ys rest) := by
  let q := ((u.set 10 0).set 23 0).set 19 (tagAt d+5)
  have enter : Early.run (KA.fmtWrite+0x15a) (frame q ys rest) innerDone Allocation.imageBank =
      Early.run (KA.fmtWrite+0x62) (frame (q.set 23 1) ys rest) finishTags Allocation.imageBank := by
    unfold q
    kernel_rfl
  have run : Early.run (KA.fmtWrite+0x15a) (frame q ys rest) innerDone Allocation.imageBank =
      some (successPC,frame (toRestore q d) ys rest) := by
    rw [enter]
    unfold finishTags q
    rw [load .lbu 20 19 0 (tagAt d+5) (KA.fmtWrite+0x66) (data.inner.word ro)]
    show Early.run _ _ _ _ = some _
    cases d <;> kernel_rfl
  unfold q at run
  rw [set_known _ _ _ h.ok,set_known _ _ _ h.index,set_known _ _ _ h.cursor] at run
  exact run

def toLiteral (r : RegMap) (w : PAddr) (xs : Bytes) (u : RegMap) (d : LogSite := .metadata) :=
  popRegs d .inner (childRegs r w xs d) (toRestore u d)

def newlineCall (q : RegMap) :=
  let s := (((q.set 23 3).set 20 1).set 12 (formatString+6))
  let s := ((s.set 10 0x0100000000000000).set 19 (formatString+7)).set 10 (KA.serialPort+2)
  ((s.set 11 (formatString+7)).set 12 1).set 1 literalPC

structure LineBytes (img : Image) : Prop where
  length : Literal img (formatString+6) 1 1
  byte : Literal img (formatString+7) 1 10
  outer : Literal img (formatString+8) 1 0

theorem EndBytes.line (h : EndBytes img d) : LineBytes img :=
  ⟨h.length,h.byte,h.outer⟩

theorem literalRun {d : LogFrame} {q : RegMap}
    (ret : Returned (childRegs r w xs d) q (localSP d))
    (data : LineBytes img) (ro : ReadOnly img (Node.Cpus.memory ys rest)) :
    Early.run returnPC (frame q ys rest) literalSites Allocation.imageBank =
      some (writerPC,frame (newlineCall q) ys rest) := by
  let z := ((((q.set 10 0).set 23 2).set 19 (formatString+6)).set 18 (KA.serialPort+2)).set 21 writerPC
  have run : Early.run returnPC (frame z ys rest) literalSites Allocation.imageBank =
      some (writerPC,frame (newlineCall z) ys rest) := by
    have enter : Early.run returnPC (frame z ys rest) literalSites Allocation.imageBank =
        Early.run (KA.fmtWrite+0x62) (frame (z.set 23 3) ys rest) (literalSites.drop 2)
          Allocation.imageBank := by unfold z; kernel_rfl
    rw [enter]
    dsimp only [literalSites,List.drop,z]
    rw [load .lbu 20 19 0 (formatString+6) (KA.fmtWrite+0x66) (data.length.word ro)]
    show Early.run _ _ _ _ = some _
    kernel_rfl
  have keep (k : BitVec 5) (hk : k ∈ saved) := ret.savedRegs k hk
  have idx : q.get 23 = 2 := keep 23 (by decide)
  have ptr : q.get 19 = formatString+6 := keep 19 (by decide)
  have out : q.get 18 = KA.serialPort+2 := keep 18 (by decide)
  have fn : q.get 21 = writerPC := keep 21 (by decide)
  unfold z at run
  rw [set_known _ _ _ ret.status,set_known _ _ _ idx,set_known _ _ _ ptr,
    set_known _ _ _ out,set_known _ _ _ fn] at run
  exact run

theorem newline (h : RangeResultAt d base limit r (childBytes r w xs d) u ys)
    (data : EndBytes img d) (ro : ReadOnly img (Node.Cpus.memory ys rest)) :
    Early.run (KA.fmtWrite+0x15a) (frame u ys rest) toNewline Allocation.imageBank =
      some (writerPC,frame (newlineCall (toLiteral r w xs u d)) ys rest) := by
  apply chain (innerEnd h data ro)
  apply chain (pop (q := toRestore u d) (d := d) (l := .inner) (savedFrames h).1 (by kernel_rfl) h.sp)
  exact literalRun (r := r) (w := w) (xs := xs) (restored d .inner (childRegs r w xs d) (toRestore u d)) data.line ro

theorem newlineArgs (q : RegMap) (data : LineBytes img) (ro : ReadOnly img (Node.Cpus.memory ys rest)) :
    WriteStr.Args Allocation.imageBank (Node.Cpus.memory ys rest) (newlineCall q) [10] := by
  refine ⟨by kernel_rfl,?_⟩
  unfold WriteStr.limit
  rw [show (newlineCall q).get 11 = formatString+7 by kernel_rfl,
    show (newlineCall q).get 12 = 1 by kernel_rfl,BitVec.add_comm (1 : PAddr)]
  exact ⟨by decide +kernel,by decide +kernel,data.byte.word ro,rfl⟩

def lineSent (q : RegMap) (v : PAddr) :=
  sent (WriteStr.requestAt (newlineCall q) (formatString+7) 1 10) (formatString+8) v

def lastTag (q : RegMap) (v : PAddr) :=
  (((lineSent q v).set 19 (formatString+8)).set 20 0).set 12 (formatString+8)

private theorem outerEnd (q : RegMap) (v : PAddr) (data : LineBytes img)
    (ro : ReadOnly img (Node.Cpus.memory ys rest)) :
    Early.run literalPC (frame (lineSent q v) ys rest) outerDone Allocation.imageBank =
      some (successPC,frame (lastTag q v) ys rest) := by
  have enter : Early.run literalPC (frame (lineSent q v) ys rest) afterText Allocation.imageBank =
      some (KA.fmtWrite+0x62,frame ((lineSent q v).set 19 (formatString+8)) ys rest) := by kernel_rfl
  apply chain enter
  unfold finishTags
  rw [load .lbu 20 19 0 (formatString+8) (KA.fmtWrite+0x66) (data.outer.word ro)]
  show Early.run _ _ _ _ = some _
  kernel_rfl

structure Outer (d : LogFrame) (r : RegMap) (xs : Bytes) (q : RegMap) (ys : Bytes) : Prop where
  saved : SavedAt ys r Layer.outer.first d
  sp : q.get 2 = localSP d
  gp : q.get 3 = r.get 3
  s10 : q.get 26 = r.get 26
  s11 : q.get 27 = r.get 27
  above : ∀ j, d.top ≤ j → ys j = xs j

theorem rangeOuter (h : RangeResultAt d base limit r (childBytes r w xs d) u ys) :
    Outer d r xs (toLiteral r w xs u d) ys :=
  ⟨(savedFrames h).2,rfl,h.gp,h.s10,h.s11,fun j hj =>
    (h.stack j (Nat.le_trans (Nat.sub_le ..) hj)).trans (child_above d _ _ _ _ hj)⟩

def closeRegs (d : LogFrame) (r q : RegMap) (v : PAddr) := popRegs d .outer r (lastTag q v)
def finalRegs (r : RegMap) (w : PAddr) (xs : Bytes) (u : RegMap) (v : PAddr) (d : LogSite := .metadata) :=
  closeRegs d r (toLiteral r w xs u d) v

theorem finishAt {d : LogFrame} {q : RegMap} (h : Outer d r xs q ys) (ra : r.get 1 = loggedPC)
    (v : PAddr) (data : LineBytes img) (ro : ReadOnly img (Node.Cpus.memory ys rest)) :
    let t := closeRegs d r q v
    Early.run literalPC (frame (lineSent q v) ys rest)
      afterNewline Allocation.imageBank = some (loggedPC,frame t ys rest) ∧
    Returned r t d.caller ∧ t.get 3 = r.get 3 ∧ t.get 26 = r.get 26 ∧ t.get 27 = r.get 27 ∧
    ∀ j, d.top ≤ j → ys j = xs j := by
  dsimp only
  refine ⟨chain (outerEnd _ _ data ro) ?_,restored d .outer _ _,h.gp,h.s10,h.s11,h.above⟩
  exact pop (d := d) (l := .outer) (q := lastTag q v) h.saved ra h.sp

theorem finishLog (h : RangeResult b r (childBytes r w xs) u ys) (args : arguments r b)
    (v : PAddr) (data : EndBytes img) (ro : ReadOnly img (Node.Cpus.memory ys rest)) :
    let t := finalRegs r w xs u v
    Early.run literalPC (frame (lineSent (toLiteral r w xs u) v) ys rest)
      afterNewline Allocation.imageBank = some (loggedPC,frame t ys rest) ∧
    Returned r t logSP ∧ t.get 3 = r.get 3 ∧
    ∀ j, 0x3d80 ≤ j → ys j = xs j := by
  obtain ⟨run,ret,gp,_,_,stack⟩ := finishAt (rangeOuter h) args.1 v data.line ro
  exact ⟨run,ret,gp,stack⟩

end M0.Runtime.Format.Console
