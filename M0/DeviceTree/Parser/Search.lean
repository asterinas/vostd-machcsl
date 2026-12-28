import M0.DeviceTree.Parser.Key

/-! Validate the FDT prefix up to the requested key using only file bytes.
If an earlier key has the same length, this sufficient test can fail. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

open M0.Runtime.Allocation.Processors
open M0.Runtime.Node.Property

def findKey (img : Image) (dt : File) (q : PAddr) (n j : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 => do
    let name ← Node.Property.lookup dt (keyOff dt j)
    if token dt j = 3 ∧ afterItem dt j ≤ Fdt.word dt 36 ∧ keyOff dt j < Fdt.word dt 32 ∧
        accepts img name = true then
      if Node.Name.index name.length = Ascii.idx n then
        if 0 < name.length ∧ equalKey img dt (Fdt.word dt 12 + keyOff dt j) q name.length = true
        then some j else none
      else findKey img dt q n (afterItem dt j) fuel
    else none

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {q : PAddr}
  {n j fuel pos : Nat}

theorem Files.search (f : Files i img m) (ok : findKey img dt q n j fuel = some pos) :
    ∃ key, Lookup.Search i.config (Node.blob pa dt :: m) pa dt q (Ascii.idx n) pos key j ∧
      keyVA pa dt (keyOff dt pos) ≠ 0 := by
  induction fuel generalizing j with
  | zero => cases ok
  | succ k ih =>
    rw [findKey] at ok
    obtain ⟨key,name,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    case isFalse => cases ok
    rename_i bounds
    obtain ⟨tag,room,inside,valid⟩ := bounds
    have field := f.field (pos := j) (key := key) ⟨tag,room,inside,name⟩ valid
    split at ok
    · rename_i same
      split at ok
      case isFalse => cases ok
      rename_i matched
      obtain ⟨positive,equal⟩ := matched
      have he := Option.some.inj ok
      subst pos
      refine ⟨key,.hit field same.symm positive ?_,field.nonzero⟩
      have endOk := f.reader.endOk
      have size := (Node.Name.keyBytes (dt := dt) (pos := Fdt.word dt 12 + keyOff dt j)
        (len := Fdt.word dt 32 - keyOff dt j) name).1
      exact f.equal (by omega) equal
    rename_i shorter
    obtain ⟨last,rest,nonzero⟩ := ih ok
    exact ⟨last,.miss field shorter rest,nonzero⟩

end M0.Runtime.Reloc
