import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Bits

/-! Splitting the logical delimiter search at any byte offset. A full
vector advances only after both halves have been proved clear. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Validate (Text writeReg branch)
open ByteScan (Storage Loop Result search preserve)

set_option maxHeartbeats 5400000
set_option maxRecDepth 65536


def first (data : Bytes) (j n : Nat) :=
  position (search data (Loop.split 64).test j n)

def Clear (d : Data) (j n : Nat) := first d.text (j+4) n = none

variable {data : Bytes} {j n i size k : Nat} {d : Data}

theorem forward (data : Bytes) (j n : Nat) :
    first data j (n+1) =
      if (Loop.split 64).test (data j) then some 0 else
        (first data (j+1) n).map Nat.succ := by
  unfold first
  rw [search]
  dsimp only
  split
  · rfl
  split
  · subst n;rfl
  cases search data (Loop.split 64).test (j+1) n <;> rfl

theorem cut (data : Bytes) (j n k : Nat) :
    first data j (n+k) =
      (first data j n).or ((first data (j+n) k).map (n+·)) := by
  induction n generalizing j with
  | zero => simp [first,search,position]
  | succ n ih =>
    rw [Nat.succ_add,forward,forward,ih,show j+(n+1) = j+1+n by omega]
    split
    · rfl
    cases first data (j+1) n with
    | some x => rfl
    | none =>
      cases first data (j+1+n) k with
      | none => rfl
      | some i =>
        change some (n + i+1) = some (n+1 + i)
        congr 1
        omega

theorem foundBefore (short : n ≤ size) (hit : first d.text (j+4) n = some i) :
    marker d j size = some i := by
  change first _ _ _ = _
  rw [← Nat.add_sub_of_le short,cut,hit]
  rfl

theorem afterClear (short : n ≤ size) (free : Clear d j n) :
    marker d j size = (first d.text (j+4+n) (size-n)).map (n+·) := by
  change first _ _ _ = _
  unfold Clear at free
  rw [← Nat.add_sub_of_le short,cut,free,Nat.add_sub_cancel_left]
  rfl

theorem Clear.advance (free : Clear d j n)
    (skip : checked (Early.read d.text (j+4+n) 8) (Early.read d.text (j+4+n+8) 8) = Ascii.mask) :
    Clear d j (n+16) := by
  unfold Clear at *
  rw [cut,free]
  cases eq : first d.text (j+4+n) 16 with
  | none => rfl
  | some i =>
    obtain ⟨lt,read⟩ := found (k:=i) (size:=16) (j:=j+4+n) d.text eq
    exact (skipped skip i lt read).elim

theorem bytes (data : Bytes) (j n : Nat) :
    (search data (Loop.split 64).test j n).bytes n ≤ n := by
  cases e : search data (Loop.split 64).test j n with
  | miss _ => exact Nat.le_refl _
  | hit i x => exact (found (k:=i) (size:=n) (j:=j) data (by rw [e];rfl)).1

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
