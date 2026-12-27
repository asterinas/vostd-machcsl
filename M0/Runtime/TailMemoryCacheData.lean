import M0.Runtime.Early.EarlyMemory
import Std.Data.TreeMap.Lemmas

/-! A sparse overlay on each owned span for long replay runs. The original
bytes remain lazy, including large regions of unused RAM. The overlay holds
only the last value at each written offset. Reads obey the same bounds and
first-covering-span rule as Early.access. -/

namespace M0.Runtime.Replay.Cached
open MachCSL LeanRV64D M0.Bare

abbrev Delta := Std.TreeMap Nat (BitVec 8)

def overlay (d : Delta) (base : Early.Bytes) (j : Nat) : BitVec 8 :=
  match d[j]? with
  | none => base j
  | some b => b

def patch (d : Delta) (off : Nat) (v : Early.Bytes) : Nat → Delta
  | 0 => d
  | n + 1 => (patch d off v n).insert (off + n) (v n)

theorem patch_eq (d : Delta) (off : Nat) (v base : Early.Bytes) (n j : Nat) :
    overlay (patch d off v n) base j =
      if off ≤ j ∧ j < off + n then v (j - off) else overlay d base j := by
  induction n with
  | zero =>
    rw [patch, ite_eq_right (by omega)]
  | succ n ih =>
    by_cases h : off + n = j
    · subst j
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
      simp [patch, overlay]
    rw [show overlay (patch d off v (n+1)) base j = overlay (patch d off v n) base j by
      simp [patch, overlay, Std.TreeMap.getElem?_insert, h]]
    rw [ih]
    split <;> split <;> first | rfl | omega

structure Span where
  source : Early.Span
  delta : Delta

def Span.ofSpan (s : Early.Span) : Span := ⟨s, ∅⟩

def Span.view (s : Span) : Early.Span :=
  {s.source with bytes := overlay s.delta s.source.bytes}

@[simp] theorem Span.view_ofSpan (s : Early.Span) : (ofSpan s).view = s := by
  have h : overlay ∅ s.bytes = s.bytes := by funext j; simp [overlay]
  simp [view, ofSpan, h]

def Span.write (s : Span) (a : Addr) (n : Nat) (v : BitVec (8*n)) : Span :=
  {s with delta := patch s.delta (s.source.offset a) (nthByte v) n}

theorem Span.view_write (s : Span) (a : Addr) (n : Nat) (v : BitVec (8*n)) :
    (s.write a n v).view = s.view.set a n (some v) := by
  simp only [write, view, Early.Span.set]
  congr 1
  funext j
  exact patch_eq s.delta (s.source.offset a) (nthByte v) s.source.bytes n j

abbrev Memory := List Span
def view (m : Memory) := m.map Span.view

def read (a : Addr) (n : Nat) : Memory → Option (BitVec (8*n))
  | [] => none
  | s :: rest => if s.source.covers a n then some (s.view.read a n) else read a n rest

def store (a : Addr) (n : Nat) (v : BitVec (8*n)) : Memory → Option Memory
  | [] => none
  | s :: rest =>
    if s.source.covers a n then some (s.write a n v :: rest)
    else (store a n v rest).map (s :: ·)

theorem read_eq (a : Addr) (n : Nat) (m : Memory) :
    Early.access a n none (view m) = (read a n m).map fun w => (w, view m) := by
  induction m with
  | nil => rfl
  | cons s rest ih =>
    change Early.access a n none (s.view :: view rest) = _
    rw [Early.access, read]
    have h : s.view.covers a n = s.source.covers a n := rfl
    rw [h, ih]
    split
    · rfl
    cases read a n rest <;> rfl

theorem store_eq (a : Addr) (n : Nat) (v : BitVec (8*n)) (m : Memory) :
    (Early.access a n (some v) (view m)).map Prod.snd = (store a n v m).map view := by
  induction m with
  | nil => rfl
  | cons s rest ih =>
    change (Early.access a n (some v) (s.view :: view rest)).map Prod.snd = _
    rw [Early.access, store]
    have h : s.view.covers a n = s.source.covers a n := rfl
    rw [h]
    split
    · simp [view, Span.view_write]
    have eq := congrArg (Option.map (s.view :: ·)) ih
    simp only [Option.map_map, Function.comp_def, view, List.map_cons] at eq ⊢
    exact eq

end M0.Runtime.Replay.Cached
