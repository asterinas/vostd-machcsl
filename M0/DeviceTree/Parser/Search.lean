import M0.DeviceTree.Parser.Key
import M0.Runtime.Allocation.LookupAbsent

/-! Validate the FDT prefix up to a matching property or a node boundary.
A mismatched name of the same length needs an actual memcmp witness.
Invalid encodings are kept distinct from a missing property. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

open M0.Runtime.Allocation.Processors
open M0.Runtime.Node.Property

def differentKey (img : Image) (dt : File) (start : Nat) (q : PAddr) (n : Nat) :=
  (List.range n).any fun k =>
    let y := roBytes img (roOffset (q + Ascii.idx k))
    equalKey img dt start q k && keyByte img (q + Ascii.idx k) y && Dtb.byte dt (start+k) != y

def seekKey (img : Image) (dt : File) (q : PAddr) (n j : Nat) : Nat → Option (Option Nat)
  | 0 => none
  | fuel+1 =>
    if token dt j = 4 then
      if j + 8 ≤ Fdt.word dt 36 then seekKey img dt q n (j+4) fuel else none
    else if token dt j = 3 then do
      let name ← Node.Property.lookup dt (keyOff dt j)
      if afterItem dt j ≤ Fdt.word dt 36 ∧ keyOff dt j < Fdt.word dt 32 ∧
          accepts img name = true then
        if Node.Name.index name.length = Ascii.idx n ∧ 0 < name.length ∧
            equalKey img dt (Fdt.word dt 12 + keyOff dt j) q name.length = true then some (some j)
        else if Node.Name.index name.length ≠ Ascii.idx n ∨
            differentKey img dt (Fdt.word dt 12 + keyOff dt j) q name.length = true then
          seekKey img dt q n (afterItem dt j) fuel
        else none
      else none
    else if j + 4 ≤ Fdt.word dt 36 ∧ (token dt j = 1 ∨ token dt j = 2) then some none
    else none

def findKey (img : Image) (dt : File) (q : PAddr) (n j fuel : Nat) :=
  (seekKey img dt q n j fuel).join

def absentKey (img : Image) (dt : File) (q : PAddr) (n j fuel : Nat) :=
  seekKey img dt q n j fuel == some none

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {q : PAddr}
  {n j fuel pos : Nat}

theorem Files.different (f : Files i img m) (bound : pos+n ≤ dt.size)
    (hit : differentKey img dt pos q n = true) (st : Bytes) :
    Lookup.Different i.config (Node.Cpus.memory st (Node.blob pa dt :: m)) (location pa pos) q n := by
  obtain ⟨k,hk,test⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true,bne_iff_ne] at test
  obtain ⟨⟨same,leg⟩,neq⟩ := test
  have lt := List.mem_range.mp hk
  have h := f.reader.file st (pos+k) (by omega)
  have eq : location pa pos + Ascii.idx k = Node.Name.location pa (pos+k) := by
    rw [location,Ascii.idx,Node.Name.location,BitVec.ofNat_add,BitVec.add_assoc]
  refine ⟨_,_,Compare.Equal.mismatch (f.equal (by omega) same st) ?_ (f.byte leg st) neq lt,
    Compare.delta_nonzero neq⟩
  rw [eq]
  exact ⟨h.1,h.2⟩

private def Sought (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File) (q : PAddr)
    (n j : Nat) : Option Nat → Prop
  | some pos => ∃ key, Lookup.Search b m pa dt q (Ascii.idx n) pos key j ∧
      keyVA pa dt (keyOff dt pos) ≠ 0
  | none => Lookup.Absent b m pa dt j q (Ascii.idx n)

private theorem Files.seek (f : Files i img m) {result : Option Nat}
    (ok : seekKey img dt q n j fuel = some result) :
    Sought i.config (Node.blob pa dt :: m) pa dt q n j result := by
  induction fuel generalizing j with
  | zero => cases ok
  | succ k ih =>
    rw [seekKey] at ok
    split at ok
    · rename_i tag
      split at ok
      case isFalse => cases ok
      rename_i room
      have rest := ih ok
      cases result with
      | none =>
        obtain ⟨t,pre,post⟩ := rest
        exact ⟨t,.nop room tag pre,post⟩
      | some pos =>
        obtain ⟨key,path,nz⟩ := rest
        exact ⟨key,.nop room tag path,nz⟩
    split at ok
    case isFalse =>
      split at ok
      case isFalse => cases ok
      rename_i stop
      cases ok
      exact ⟨j,.here,stop⟩
    rename_i tag
    obtain ⟨key,name,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    case isFalse => cases ok
    rename_i bounds
    obtain ⟨room,inside,valid⟩ := bounds
    have field := f.field (pos := j) (key := key) ⟨tag,room,inside,name⟩ valid
    have bound : Fdt.word dt 12 + keyOff dt j + key.length ≤ dt.size := by
      have endOk := f.reader.endOk
      have size := (Node.Name.keyBytes (dt := dt) (pos := Fdt.word dt 12 + keyOff dt j)
        (len := Fdt.word dt 32 - keyOff dt j) name).1
      omega
    split at ok
    · rename_i matched
      obtain ⟨same,positive,equal⟩ := matched
      cases ok
      exact ⟨key,.hit field same.symm positive (f.equal bound equal),field.nonzero⟩
    split at ok
    case isFalse => cases ok
    rename_i missed
    have bad : Lookup.Miss i.config (Node.blob pa dt :: m) (keyVA pa dt (keyOff dt j))
        q (Ascii.idx n) key := by
      by_cases same : Node.Name.index key.length = Ascii.idx n
      · exact .inr ⟨same,f.different bound (missed.resolve_left (fun h => h same))⟩
      exact .inl same
    have rest := ih ok
    cases result with
    | none =>
      obtain ⟨t,pre,post⟩ := rest
      exact ⟨t,.skip field bad pre,post⟩
    | some pos =>
      obtain ⟨last,path,nz⟩ := rest
      exact ⟨last,.miss field bad path,nz⟩

theorem findKey_iff : findKey img dt q n j fuel = some pos ↔
    seekKey img dt q n j fuel = some (some pos) := by
  unfold findKey
  cases seekKey img dt q n j fuel <;> simp

theorem Files.search (f : Files i img m) (ok : findKey img dt q n j fuel = some pos) :
    ∃ key, Lookup.Search i.config (Node.blob pa dt :: m) pa dt q (Ascii.idx n) pos key j ∧
      keyVA pa dt (keyOff dt pos) ≠ 0 :=
  f.seek (findKey_iff.mp ok)

theorem Files.absent (f : Files i img m) (ok : absentKey img dt q n j fuel = true) :
    Lookup.Absent i.config (Node.blob pa dt :: m) pa dt j q (Ascii.idx n) :=
  f.seek (beq_iff_eq.mp ok)

theorem presentKey (ok : findKey img dt q n j fuel = some pos) :
    absentKey img dt q n j fuel = false := by
  rw [absentKey,findKey_iff.mp ok]
  rfl

end M0.Runtime.Reloc
