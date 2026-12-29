import M0.DeviceTree.Ascii.Text

/-! A possibly empty suffix of the slice is checked one byte at a time.
The inner loop counts down in two's complement until it meets -len. -/

namespace M0.Runtime.Ascii
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Stack
open M0.Runtime.Node (one sites blob)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

variable [w : Stack.Window]

def tailPC := rv_pc% KA.fromUtf8 [63]
def tailNext := rv_pc% KA.fromUtf8 [65]
def tailEnd := rv_pc% KA.fromUtf8 [68]

structure Tail (r : RegMap) (p : PAddr) (i n : Nat) : Prop where
  ptr : r.get 13 = atByte p i
  left : r.get 18 = -(idx i)
  last : r.get 16 = -(idx n)

variable {bank : RamBank} {r : RegMap} {st : Bytes} {m : Memory} {p : PAddr} {i n : Nat}

theorem tailByte (text : Text bank m p n) (h : Tail r p i n) (hi : i < n) (st : Bytes) :
    ∃ t, program.run bank tailPC (frame r st m) 1 = some (tailNext,frame t st m) ∧
      Kept r t ∧ Tail t p i n := by
  obtain ⟨x,mem,ok⟩ := text.byte st i hi
  let t := r.set 25 (x.signExtend 64)
  have he : effective r 13 0 = atByte p i := by
    change r.get 13 + 0#64 = _
    rw [BitVec.add_zero,h.ptr]
  have hc : bcond .BLT (t.get 25) (t.get 0) = false := nonnegative ok
  refine ⟨t,?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,h.ptr,h.left,h.last⟩
  rw [one Blocks.fromUtf8_at63]
  simp only [sites,Blocks.fromUtf8_at63,basic,Option.getD_some]
  rw [byteLoad true 25 13 0 (rv_pc% KA.fromUtf8 [64]) mem he]
  change Early.run _ (frame t st m) _ _ = _
  rw [branch .BLT 25 0 0x84 false tailNext hc]
  rfl

def advanced (r : RegMap) :=
  (r.set 18 (applyWord (· + ·) (r.get 18) (-1))).set 13 (applyWord (· + ·) (r.get 13) 1)

omit w in
theorem advanced_inv (h : Tail r p i n) : Tail (advanced r) p (i+1) n := by
  refine ⟨?_,?_,h.last⟩
  · change applyWord (· + ·) (r.get 13) 1 = _
    rw [applyWord_eq,h.ptr,ptr_succ]
  change applyWord (· + ·) (r.get 18) (-1) = _
  rw [applyWord_eq,h.left,← idx_succ,BitVec.neg_add,BitVec.sub_eq_add_neg]

theorem tailAdvance (bank : RamBank) (h : Tail r p i n) (hi : i < n) (hn : n < 2^64)
    (st : Bytes) (m : Memory) :
    program.run bank tailNext (frame r st m) 1 =
      some (if i+1 = n then tailEnd else tailPC,frame (advanced r) st m) := by
  have inv := advanced_inv h
  have eq : (advanced r).get 16 = (advanced r).get 18 ↔ i+1 = n := by
    rw [inv.left,inv.last]
    constructor
    · intro e
      have hh := congrArg (fun x => (-x : PAddr).toNat) e
      simp only [BitVec.neg_neg,idx_eq hn,idx_eq (show i+1 < 2^64 by omega)] at hh
      exact hh.symm
    rintro rfl
    rfl
  rw [one Blocks.fromUtf8_at65]
  simp only [sites,Blocks.fromUtf8_at65,basic,Option.getD_some]
  rw [core (rv_pc% KA.fromUtf8 [66]) 18 (applyWord (· + ·) (r.get 18) (-1)),
      core (rv_pc% KA.fromUtf8 [67]) 13 (applyWord (· + ·) (r.get 13) 1)]
  change Early.run _ (frame (advanced r) st m) _ _ = _
  split
  · rename_i last
    rw [branch .BNE 16 18 (-12) false tailEnd (by simp [bcond]; exact eq.mpr last)]
    rfl
  rename_i more
  rw [branch .BNE 16 18 (-12) true tailPC (by simp [bcond]; exact fun e => more (eq.mp e))]
  rfl

theorem tail {r : RegMap} {i : Nat} (text : Text bank m p n) (h : Tail r p i n) (hi : i < n) (st : Bytes) :
    ∃ blocks t, program.run bank tailPC (frame r st m) blocks = some (resultPC,frame t st m) ∧
      Kept r t := by
  obtain ⟨u,load,kept,inv⟩ := tailByte text h hi st
  have step := tailAdvance bank inv hi text.small st m
  have keep : Kept r (advanced u) := kept.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  split at step
  · have out : program.run bank tailEnd (frame (advanced u) st m) 1 =
        some (resultPC,frame (advanced u) st m) := by kernel_rfl
    exact ⟨_,_,Program.chain (Program.chain load step) out,keep⟩
  obtain ⟨_,_,run,rest⟩ := tail text (advanced_inv inv) (by omega) st
  exact ⟨_,_,Program.chain (Program.chain load step) run,keep.trans rest⟩
termination_by n - i
decreasing_by omega

end M0.Runtime.Ascii
