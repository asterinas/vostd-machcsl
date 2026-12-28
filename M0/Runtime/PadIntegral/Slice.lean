import M0.Runtime.PadIntegral.Spec
import M0.Runtime.LowerHex.Slice

/-! The conversion buffer is above the two new stack frames. Commute
the writes to derive the writer precondition from LowerHex.Output,
without replaying any digit stores. -/
namespace M0.Runtime.PadIntegral
open MachCSL M0.Early M0.Mapped
open Format.Spill

set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

def stack (b : LowerHex.Buffer) : Stack := ⟨b.sp,b.base,b.size,b.top-24⟩

private theorem pushCongr {xs ys : Bytes} {j : Nat} (eq : xs j = ys j)
    (top : Nat) (r : RegMap) (regs : List (BitVec 5)) (i : Nat) :
    pushAll top r xs regs i j = pushAll top r ys regs i j := by
  induction regs generalizing i xs ys with
  | nil => exact eq
  | cons a regs ih =>
    simp only [pushAll,List.zipIdx_cons,List.foldl_cons]
    apply ih
    simp only [write,eq]

variable {l : Layout} {f : Formatter} {b : LowerHex.Buffer} {bank : RamBank}
    {m : Memory} {xs : Bytes} {r q : RegMap} {ds : List LowerHex.Byte} {x : PAddr}
    {hex : LowerHex.Layout}

def written (l : Layout) (b : LowerHex.Buffer) (f : Formatter) (q : RegMap)
    (xs : Bytes) (ds : List LowerHex.Byte) :=
  scratch l (stack b) f q (LowerHex.deposit xs b.top ds)

theorem commute (slots : Valid (stack b) bank) (out : LowerHex.Output hex b r x q ds)
    (l : Layout) (f : Formatter) (xs : Bytes) :
    written l b f q xs ds = LowerHex.deposit (scratch l (stack b) f q xs) b.top ds := by
  have room : 176 ≤ b.top-24 := slots.room
  have := out.bounds
  funext j
  unfold written
  by_cases h : j < b.top-ds.length ∨ b.top ≤ j
  · rw [LowerHex.outside _ _ (by omega) h]
    unfold scratch pushed
    apply pushCongr
    apply pushCongr
    exact LowerHex.outside _ _ (by omega) h
  · rw [outside slots _ _ _ _ _ (Or.inr (by change b.top-24 ≤ j; omega))]
    let i := b.top-1-j
    have bound : i < ds.length := by unfold i; omega
    have pos : j = b.top - 1 - i := by unfold i; omega
    rw [pos,
      LowerHex.digit _ ds (by omega) bound,LowerHex.digit _ ds (by omega) bound]

theorem writer (slots : Valid (stack b) bank) (buf : LowerHex.BufferValid b bank)
    (out : LowerHex.Output hex b r x q ds) (l : Layout) (f : Formatter) (xs : Bytes) :
    WriteStr.Args bank (b.mem (written l b f q xs ds) m)
      (forwarded l (stack b) f q) ds.reverse := by
  rw [commute slots out]
  exact out.writer buf _ rfl rfl

end M0.Runtime.PadIntegral
