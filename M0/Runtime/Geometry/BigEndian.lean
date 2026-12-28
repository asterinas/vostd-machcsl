import M0.Runtime.Geometry.ParseMemory

/-! The big-endian u64 decoder used for FDT memory tuples. The
compiled code first forms two little-endian 32-bit words and then
selects individual byte lanes with shifts and masks. -/

namespace M0.Runtime.Geometry.BigEndian
open MachCSL M0.Bare

set_option maxHeartbeats 200000
set_option maxRecDepth 32768

abbrev Byte := BitVec 8
structure Eight where
  a : Byte
  b : Byte
  c : Byte
  d : Byte
  e : Byte
  f : Byte
  g : Byte
  h : Byte

def u (x : Byte) := BitVec.setWidth 64 x
def block (a b c d : Byte) : Addr :=
  ((u d <<< 24) ||| (u c <<< 16)) ||| ((u b <<< 8) ||| u a)

def srliw (x : Addr) := BitVec.signExtend 64 ((x.extractLsb' 0 32) >>> 24)
def mask (k : Nat) := BitVec.setWidth 64 (BitVec.allOnes 8) <<< k

private theorem masked (x : Addr) (n k : Nat) :
    ((x >>> n) &&& mask k) = (u (x.extractLsb' (n+k) 8) <<< k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [mask,u,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes,BitVec.getLsbD_extractLsb']
  have small : j-k < 64 := by omega
  by_cases h : j < k
  · simp [h]
  simp [h,hj,small,show n + k + (j-k) = n+j by omega,Bool.and_comm]

private theorem srliw_eq (x : Addr) : srliw x = u (x.extractLsb' 24 8) := by
  have zero : ((x.extractLsb' 0 32) >>> 24).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last,BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_of_ge _ _ (by decide)]
  rw [srliw,BitVec.signExtend_eq_setWidth_of_msb_false zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [u,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',
    Nat.zero_add,show 24 + i < 32 ↔ i < 8 by omega]

private theorem block_eq (a b c d : Byte) :
    block a b c d = (d ++ c ++ b ++ a).setWidth 64 := by
  rw [BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or,block,← BitVec.or_assoc _ (u b <<< 8)]
  rfl

namespace Eight
def low (x : Eight) := block x.a x.b x.c x.d
def high (x : Eight) := block x.e x.f x.g x.h
def raw (x : Eight) := (x.high <<< 32) ||| x.low
def value (x : Eight) : Addr := (x.a ++ x.b ++ x.c ++ x.d) ++ (x.e ++ x.f ++ x.g ++ x.h)
def assembled (x : Eight) : Addr :=
  let y := x.raw
  let lo := (((y >>> 8) &&& mask 24) ||| ((y >>> 24) &&& mask 16)) |||
    ((u x.g <<< 8) ||| srliw x.high)
  let hi := (((x.low &&& mask 8) <<< 40) ||| (u x.a <<< 56)) |||
    (((y &&& mask 16) <<< 24) ||| (srliw y <<< 32))
  lo ||| hi

private theorem raw_eq (x : Eight) :
    x.raw = (x.h ++ x.g ++ x.f ++ x.e) ++ (x.d ++ x.c ++ x.b ++ x.a) := by
  rw [raw,low,high,block_eq,block_eq]
  exact BitVec.setWidth_append_eq_shiftLeft_setWidth_or.symm.trans (BitVec.setWidth_eq _)

private theorem bytes (x : Eight) :
    x.raw.extractLsb' 32 8 = x.e ∧ x.raw.extractLsb' 40 8 = x.f ∧
    x.raw.extractLsb' 16 8 = x.c ∧ x.raw.extractLsb' 24 8 = x.d ∧
    x.high.extractLsb' 24 8 = x.h ∧ x.low.extractLsb' 8 8 = x.b := by
  rw [raw_eq,high,low,block_eq,block_eq]
  simp only [BitVec.extractLsb'_setWidth_of_le (by decide : 24+8 ≤ 64),
    BitVec.extractLsb'_setWidth_of_le (by decide : 8+8 ≤ 64)]
  repeat' constructor
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,hi,decide_true,Bool.true_and]
    repeat' first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    try congr 1; omega

private theorem order (a b c d e f g h : Addr) :
    (e ||| f ||| (g ||| h)) ||| ((b ||| a) ||| (c ||| d)) =
      (a ||| b ||| c ||| d) ||| (e ||| f ||| g ||| h) := by
  rw [BitVec.or_comm b a,← BitVec.or_assoc (a ||| b) c,
    ← BitVec.or_assoc (e ||| f) g,BitVec.or_comm]

private theorem arrange (a b c d e f g h : Byte) :
    ((u e <<< 24) ||| (u f <<< 16) ||| ((u g <<< 8) ||| u h)) |||
      (((u b <<< 8 <<< 40) ||| (u a <<< 56)) ||| ((u c <<< 16 <<< 24) ||| (u d <<< 32))) =
    (((u a <<< 24) ||| (u b <<< 16) ||| (u c <<< 8) ||| u d) <<< 32) |||
      ((u e <<< 24) ||| (u f <<< 16) ||| (u g <<< 8) ||| u h) := by
  rw [BitVec.shiftLeft_or_distrib,BitVec.shiftLeft_or_distrib,BitVec.shiftLeft_or_distrib]
  rw [← BitVec.shiftLeft_add (u b) 8 40,← BitVec.shiftLeft_add (u c) 16 24]
  rw [← BitVec.shiftLeft_add (u a) 24 32,← BitVec.shiftLeft_add (u b) 16 32,
    ← BitVec.shiftLeft_add (u c) 8 32]
  simp only [Nat.reduceAdd]
  exact order _ _ _ _ _ _ _ _

theorem decoded (x : Eight) : x.assembled = x.value := by
  obtain ⟨e,f,c,d,h,b⟩ := bytes x
  have m (v : Addr) (k : Nat) : v &&& mask k = u (v.extractLsb' k 8) <<< k := by
    simpa using masked v 0 k
  have z : x.value = x.value.setWidth 64 := (BitVec.setWidth_eq _).symm
  unfold assembled
  dsimp only
  rw [masked,masked,m,m,srliw_eq,srliw_eq,z]
  simp only [Nat.reduceAdd,e,f,c,d,h,b]
  unfold value
  rw [BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
    BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or,
    BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or]
  exact arrange x.a x.b x.c x.d x.e x.f x.g x.h

def fromFile (dt : File) (j : Nat) : Eight :=
  ⟨Dtb.byte dt (j+0),Dtb.byte dt (j+1),Dtb.byte dt (j+2),Dtb.byte dt (j+3),
    Dtb.byte dt (j+4),Dtb.byte dt (j+5),Dtb.byte dt (j+6),Dtb.byte dt (j+7)⟩

theorem file (dt : File) (j : Nat) : (fromFile dt j).value.toNat = Fdt.be dt j 8 := by
  have hb (k : Nat) : dt.byte k < 2^8 := by
    unfold Binary.File.byte
    split
    · exact Nat.mod_lt _ (by decide)
    · decide
  simp only [value,fromFile,Dtb.byte,BitVec.toNat_append_eq_mul_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hb _),Fdt.be]
  omega

end Eight
end M0.Runtime.Geometry.BigEndian
