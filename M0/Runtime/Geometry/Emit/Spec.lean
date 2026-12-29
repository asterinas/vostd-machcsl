import M0.Code.Advance
import M0.Runtime.Geometry.Search.Spec
import M0.Runtime.Early.ByteRanges

/-! Encoding the scratch table for the region normalizer. A row occupies
24 bytes. The seven bytes after its discriminant are left untouched. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

/-- The index is the number of records already written. The branch
depends on the next endpoint, independently of the record number. -/
structure EmitSlot where
  index : Nat
  within : index < 512
  tag : Addr
  more : Bool

def push := Merge.normalizeRegions_at246 ++ Merge.normalizeRegions_at247
def exit := rv_next% base [260]
def after (p : EmitSlot) := if p.more then cursor else exit
def count (xs : Bytes) (n : Nat) := write xs 0x3000 8 (word n)
def appendRow (i : Nat) (xs : Bytes) (x : Region) :=
  let off := i * 24
  let xs := write xs off 8 x.start
  let xs := count xs (i + 1)
  let xs := write xs (off + 8) 8 x.size
  write xs (off + 16) 1 x.tag

def deposit (p : EmitSlot) (xs : Bytes) (x len : Addr) :=
  appendRow p.index xs ⟨x,len,Store.value .sb p.tag⟩

def emitAll : Nat → Bytes → List Region → Bytes
  | _, xs, [] => xs
  | i, xs, x :: rest => emitAll (i+1) (appendRow i xs x) rest

theorem appendRow_count {i : Nat} (hi : i < 512) (xs : Bytes) (x : Region) :
    read (appendRow i xs x) 0x3000 8 = word (i+1) := by
  simp (disch := omega) only [appendRow,readDisjoint]
  generalize write xs (i * 24) 8 x.start = ys
  exact pack_eq _

theorem appendRow_fields {i : Nat} (hi : i < 512) (xs : Bytes) (x : Region) :
    x.atOffset (appendRow i xs x) (i * 24) := by
  simp (disch := omega) only [Region.atOffset,appendRow,count,readDisjoint,readBack]
  rw [write,ite_eq_left (by omega),Nat.sub_self]
  simp [nthByte]

theorem appendRow_keep {i j : Nat} (xs : Bytes) (x : Region)
    (hj : j < 0x3000) (h : j < i*24 ∨ i*24+17 ≤ j) : appendRow i xs x j = xs j := by
  unfold appendRow count
  repeat rw [write,ite_eq_right (by omega)]

theorem encodes_append {xs : Bytes} {rs : List Region} (enc : encodes xs rs)
    (fits : rs.length < 512) (x : Region) :
    encodes (appendRow rs.length xs x) (rs ++ [x]) := by
  refine ⟨by rw [List.length_append,List.length_singleton]; exact appendRow_count fits xs x,?_⟩
  intro i hi
  by_cases h : i < rs.length
  · rw [List.getElem_append_left h]
    have old := enc.2 i h
    simp (disch := omega) only [Region.atOffset,appendRow,count,readDisjoint]
    exact ⟨old.1,old.2.1,(appendRow_keep xs x (by omega) (.inl (by omega))).trans old.2.2⟩
  · simp only [List.length_append,List.length_singleton] at hi
    obtain rfl : i = rs.length := by omega
    simp only [List.getElem_append_right (show rs.length ≤ rs.length from Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero]
    exact appendRow_fields fits _ _

theorem emitAll_encodes {xs : Bytes} {rs : List Region} (enc : encodes xs rs)
    (add : List Region) (fits : rs.length + add.length ≤ 512) :
    encodes (emitAll rs.length xs add) (rs ++ add) := by
  induction add generalizing xs rs with
  | nil => simpa [emitAll] using enc
  | cons x rest ih =>
    simp only [List.length_cons] at fits
    have step := ih (encodes_append enc (by omega) x)
      (by simp only [List.length_append,List.length_singleton]; omega)
    simpa only [emitAll,List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] using step

end M0.Runtime.Geometry.Normalize
