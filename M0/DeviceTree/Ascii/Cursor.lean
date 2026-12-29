import M0.DeviceTree.Ascii.Tail

/-! Switching from the word scanner to the last partial chunk. Landing
exactly on the end of the slice never triggers another load. -/

namespace M0.Runtime.Ascii
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Stack
open M0.Runtime.Node (one sites blob)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

variable [w : Stack.Window]

def switchPC := rv_pc% KA.fromUtf8 [60]
def setupPC := rv_pc% KA.fromUtf8 [61]
def widePC := rv_pc% KA.fromUtf8 [50]
def finishPC := rv_pc% KA.fromUtf8 [104]
def leadPC := rv_pc% KA.fromUtf8 [43]
def delta (p : PAddr) := ((p+7) &&& (-8)) - p
def low (p : PAddr) (i : Nat) := (delta p - idx i) &&& 7

structure Cursor (r : RegMap) (p : PAddr) (n i : Nat) : Prop where
  ptr : r.get 11 = p
  size : r.get 12 = idx n
  pos : r.get 13 = idx i
  start : r.get 14 = delta p
  stop : r.get 15 = idx (n-15)
  last : r.get 16 = -(idx n)

variable {bank : RamBank} {r : RegMap} {m : Memory} {p : PAddr} {i n : Nat}

omit w in
theorem ult {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (idx x).ult (idx y) = decide (x < y) := by
  rw [BitVec.ult_eq_decide,idx_eq hx,idx_eq hy]

def prepare (r : RegMap) (p : PAddr) (i : Nat) := (r.set 18 (-(idx i))).set 13 (atByte p i)

theorem tailSetup (bank : RamBank) (h : Cursor r p n i) (st : Bytes) (m : Memory) :
    program.run bank setupPC (frame r st m) 1 = some (tailPC,frame (prepare r p i) st m) := by
  rw [one Blocks.fromUtf8_at61]
  simp only [sites,Blocks.fromUtf8_at61,basic,Option.getD_some]
  rw [core (rv_pc% KA.fromUtf8 [62]) 18 (applyWord (· - ·) 0#64 (r.get 13)),applyWord_eq,h.pos,
    BitVec.zero_sub,core tailPC 13 (applyWord (· + ·) (r.get 13) (r.get 11)),applyWord_eq,h.pos,h.ptr,
    BitVec.add_comm]
  rfl

theorem exactEnd (bank : RamBank) (h : Cursor r p n n) (st : Bytes) (m : Memory) :
    program.run bank finishPC (frame r st m) 2 = some (resultPC,frame r st m) := by
  have hc : bcond .BLTU (r.get 13) (r.get 12) = false := by
    rw [bcond,h.pos,h.size,BitVec.ult_eq_decide]
    simp
  have a : program.run bank finishPC (frame r st m) 1 =
      some ((rv_pc% KA.fromUtf8 [105]),frame r st m) := by
    rw [one Blocks.fromUtf8_at104]
    simp only [sites,Blocks.fromUtf8_at104,basic,Option.getD_some]
    rw [branch .BLTU 13 12 (-0xd8) false (rv_pc% KA.fromUtf8 [105]) hc]
    rfl
  exact Program.chain a (show program.run bank (rv_pc% KA.fromUtf8 [105]) (frame r st m) 1 =
    some (resultPC,frame r st m) by kernel_rfl)

theorem finish (text : Text bank m p n) (h : Cursor r p n i) (hi : i ≤ n) (st : Bytes) :
    ∃ blocks t, program.run bank switchPC (frame r st m) blocks = some (resultPC,frame t st m) ∧
      Kept r t := by
  have ht : bcond .BGEU (r.get 13) (r.get 12) = decide (n ≤ i) := by
    rw [bcond,h.pos,h.size,ult (Nat.lt_of_le_of_lt hi text.small) text.small]
    by_cases h : n ≤ i
    · rw [decide_eq_true h,decide_eq_false (Nat.not_lt_of_ge h)]; rfl
    rw [decide_eq_false h,decide_eq_true (Nat.lt_of_not_ge h)]; rfl
  have a : program.run bank switchPC (frame r st m) 1 =
      some (if n ≤ i then finishPC else setupPC,frame r st m) := by
    rw [one Blocks.fromUtf8_at60]
    simp only [sites,Blocks.fromUtf8_at60,basic,Option.getD_some]
    by_cases e : n ≤ i
    · rw [ite_eq_left e,branch .BGEU 13 12 0x96 true finishPC (ht.trans (decide_eq_true e))]
      rfl
    rw [ite_eq_right e,branch .BGEU 13 12 0x96 false setupPC (ht.trans (decide_eq_false e))]
    rfl
  split at a
  · have eq : i = n := by omega
    subst i
    exact ⟨_,_,Program.chain a (exactEnd bank h st m),.refl _⟩
  have inv : Tail (prepare r p i) p i n := ⟨rfl,rfl,h.last⟩
  obtain ⟨_,_,exec,out⟩ := tail text inv (by omega) st
  have keep : Kept r (prepare r p i) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨_,_,Program.chain (Program.chain a (tailSetup bank h st m)) exec,keep.trans out⟩

end M0.Runtime.Ascii
