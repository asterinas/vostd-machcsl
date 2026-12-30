import M0.Runtime.Kspace.Table.Enter.Lookup
import M0.Runtime.Metadata.Borrow.Encode.Physical

/-! Root-page contents after any successful prefix. Indices are slots,
not virtual addresses. The same byte function is owned by the caller,
loaded through Enter.readPath and changed by Enter.storePath. -/
namespace M0.Runtime.Kspace.Table.Loop
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Enter (selected)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

def insert (f : Bytes) (i : Nat) (a : PAddr) :=
  write f (8 * i) 8 (Encode.encoded a 0)

def fill (f : Bytes) (i : Nat) : List PAddr → Bytes
  | [] => f
  | a :: xs => fill (insert f i a) (i+1) xs

variable {f : Bytes} {i j : Nat} {a : PAddr} {xs ys : List PAddr}

theorem append (f : Bytes) (i : Nat) (xs ys : List PAddr) :
    fill f i (xs ++ ys) = fill (fill f i xs) (i + xs.length) ys := by
  induction xs generalizing f i with
  | nil => rw [List.nil_append,List.length_nil,Nat.add_zero,fill]
  | cons a xs ih =>
    rw [List.cons_append,fill,ih,fill,List.length_cons]
    rw [show i + 1 + xs.length = i + (xs.length + 1) by omega]

theorem wrote (f : Bytes) (i : Nat) (a : PAddr) :
    selected (insert f i a) i = Encode.encoded a 0 := by
  apply read_word
  intro k hk
  simp only [insert,write,ite_eq_left (by omega : 8 * i ≤ 8 * i + k ∧
    8 * i + k < 8 * i + 8),Nat.add_sub_cancel_left]

theorem outsideByte (f : Bytes) (i : Nat) (xs : List PAddr) (k : Nat)
    (out : k < 8 * i ∨ 8 * (i + xs.length) ≤ k) :
    fill f i xs k = f k := by
  induction xs generalizing f i with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons] at out
    rw [fill,ih _ _ (by omega)]
    exact ite_eq_right (by omega)

theorem unchanged (out : j < i ∨ i + xs.length ≤ j) :
    selected (fill f i xs) j = selected f j := by
  apply read_ext
  intro k hk
  exact outsideByte _ _ _ _ (by omega)

theorem installed (hit : xs[j]? = some a) :
    selected (fill f i xs) (i+j) = Encode.encoded a 0 := by
  induction xs generalizing f i j with
  | nil => simp at hit
  | cons b xs ih =>
    cases j with
    | zero =>
      have eq : b = a := Option.some.inj hit
      rw [fill,unchanged (.inl (by omega)),Nat.add_zero,eq,wrote]
    | succ j =>
      rw [fill,show i + (j+1) = i+1+j by omega]
      exact ih hit

theorem untouched (out : j < i ∨ i + xs.length ≤ j) :
    selected (fill (fun _ => 0) i xs) j = 0 := by rw [unchanged out,Enter.selectedZero]

theorem pointer (hit : xs[j]? = some a) (fits : Encode.Fits a) :
    selected (fill f i xs) (i+j) = kPtr ((a >>> 12).setWidth 44) := by
  rw [installed hit,fits.pointer]

theorem decode (hit : xs[j]? = some a) (fits : Encode.Fits a) :
    ((selected (fill f i xs) (i+j)) <<< 2) &&& Setup.ppnMask = a := by
  rw [installed hit,fits.decode]

theorem valid (hit : xs[j]? = some a) (fits : Encode.Fits a) :
    selected (fill f i xs) (i+j) &&& 1 = 1 := by
  rw [pointer hit fits]
  exact kPtr_valid _

end M0.Runtime.Kspace.Table.Loop
