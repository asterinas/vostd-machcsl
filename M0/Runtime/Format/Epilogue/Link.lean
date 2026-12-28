import M0.Runtime.Format.Epilogue.Proof
import M0.Runtime.Format.RangePoint

/-! Use the saved words in the original stack, including the intervening
nested calls, to discharge both instances of the formatter epilogue. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped M0.FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {b : BootConfig} {r u : RegMap} {w : PAddr} {xs ys : Bytes} {img : Image}
  {rest : Memory}

private theorem outerPreserved (r : RegMap) (w : PAddr) (xs : Bytes) (j : Nat)
    (lo : 0x3d28 ≤ j) : childBytes r w xs j = spill r xs j := by
  have fmt (st : Bytes) : formatter st j = st j := by
    unfold formatter
    repeat' rw [write,ite_eq_right (by omega)]
  have push (q : RegMap) (st : Bytes) : pushed q st j = st j :=
    (outside q _ padSaved 14 j (by decide) (.inr (by omega))).trans (fmt _)
  unfold childBytes innerSaved childStack stored buffer
  rw [outside _ _ _ 14 j (by decide) (.inr (by omega)),fmt,push,push]

theorem savedFrames (h : RangeResult b r (childBytes r w xs) u ys) :
    SavedAt ys (childRegs r w xs) Depth.inner.top ∧ SavedAt ys r Depth.outer.top := by
  constructor
  · intro j hj
    refine Eq.trans (Allocation.read_ext ys (childBytes r w xs) _ _ ?_)
      (restore _ _ saved 14 j (by decide) hj)
    intro a ha
    change j < 11 at hj
    apply h.stack
    change 0x3cb8 ≤ slot (14+j) + a
    unfold slot Spill.slot
    omega
  · intro j hj
    change j < 11 at hj
    change read ys (slot (0+j)) 8 = _
    rw [Nat.zero_add]
    refine Eq.trans (Allocation.read_ext ys (spill r xs) _ _ ?_) (saved_word _ _ j hj)
    intro a ha
    have lo : 0x3d28 ≤ slot j + a := by unfold slot Spill.slot; omega
    exact (h.stack _ (by omega)).trans (outerPreserved _ _ _ _ lo)

def toRestore (q : RegMap) :=
  (((q.set 23 1).set 20 0).set 12 (Metadata.message+54))

private theorem innerEnd (h : RangeResult b r (childBytes r w xs) u ys)
    (data : EndBytes img) (ro : ReadOnly img (Node.Cpus.memory ys rest)) :
    Early.run (KA.fmtWrite+0x15a) (frame u ys rest) innerDone Allocation.imageBank =
      some (successPC,frame (toRestore u) ys rest) := by
  let q := ((u.set 10 0).set 23 0).set 19 (Metadata.message+54)
  have enter : Early.run (KA.fmtWrite+0x15a) (frame q ys rest) innerDone Allocation.imageBank =
      Early.run (KA.fmtWrite+0x62) (frame (q.set 23 1) ys rest) finishTags Allocation.imageBank := by
    unfold q
    kernel_rfl
  have run : Early.run (KA.fmtWrite+0x15a) (frame q ys rest) innerDone Allocation.imageBank =
      some (successPC,frame (toRestore q) ys rest) := by
    rw [enter]
    unfold finishTags q
    rw [load .lbu 20 19 0 (Metadata.message+54) (KA.fmtWrite+0x66) (data.inner.word ro)]
    show Early.run _ _ _ _ = some _
    kernel_rfl
  unfold q at run
  rw [set_known _ _ _ h.ok,set_known _ _ _ h.index,set_known _ _ _ h.cursor] at run
  exact run

def toLiteral (r : RegMap) (w : PAddr) (xs : Bytes) (u : RegMap) :=
  popRegs .inner (childRegs r w xs) (toRestore u)

def newlineCall (q : RegMap) :=
  let s := (((q.set 23 3).set 20 1).set 12 (formatString+6))
  let s := ((s.set 10 0x0100000000000000).set 19 (formatString+7)).set 10 (KA.serialPort+2)
  ((s.set 11 (formatString+7)).set 12 1).set 1 literalPC

theorem newline (h : RangeResult b r (childBytes r w xs) u ys)
    (data : EndBytes img) (ro : ReadOnly img (Node.Cpus.memory ys rest)) :
    Early.run (KA.fmtWrite+0x15a) (frame u ys rest) toNewline Allocation.imageBank =
      some (writerPC,frame (newlineCall (toLiteral r w xs u)) ys rest) := by
  apply chain (innerEnd h data ro)
  apply chain (pop (q := toRestore u) (d := .inner) (savedFrames h).1 (by kernel_rfl) h.sp)
  let q := toLiteral r w xs u
  have enter : Early.run returnPC (frame q ys rest) literalSites Allocation.imageBank =
      Early.run (KA.fmtWrite+0x62) (frame (q.set 23 3) ys rest) (literalSites.drop 2)
        Allocation.imageBank := by unfold q; kernel_rfl
  change Early.run returnPC (frame q ys rest) literalSites Allocation.imageBank = some _
  rw [enter]
  dsimp only [literalSites,List.drop,q]
  rw [load .lbu 20 19 0 (formatString+6) (KA.fmtWrite+0x66) (data.length.word ro)]
  show Early.run _ _ _ _ = some _
  kernel_rfl

theorem newlineArgs (q : RegMap) (data : EndBytes img) (ro : ReadOnly img (Node.Cpus.memory ys rest)) :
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

private theorem outerEnd (q : RegMap) (v : PAddr) (data : EndBytes img)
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

def finalRegs (r : RegMap) (w : PAddr) (xs : Bytes) (u : RegMap) (v : PAddr) :=
  popRegs .outer r (lastTag (toLiteral r w xs u) v)

theorem finishLog (h : RangeResult b r (childBytes r w xs) u ys) (args : arguments r b)
    (v : PAddr) (data : EndBytes img) (ro : ReadOnly img (Node.Cpus.memory ys rest)) :
    let t := finalRegs r w xs u v
    Early.run literalPC (frame (lineSent (toLiteral r w xs u) v) ys rest)
      afterNewline Allocation.imageBank = some (loggedPC,frame t ys rest) ∧
    Returned r t logSP ∧ t.get 3 = r.get 3 ∧
    ∀ j, 0x3d80 ≤ j → ys j = xs j := by
  dsimp only
  refine ⟨chain (outerEnd _ _ data ro) ?_,restored .outer _ _,h.gp,?_⟩
  · exact pop (d := .outer) (q := lastTag (toLiteral r w xs u) v) (savedFrames h).2 args.1 rfl
  intro j hj
  exact (h.stack _ (by omega)).trans (child_above _ _ _ _ hj)

end M0.Runtime.Format.Console
