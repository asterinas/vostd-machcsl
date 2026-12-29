import M0.DeviceTree.Parser.Bytes
import M0.DeviceTree.ISA.Lookup

/-! A single checked property lookup yields its presence, length and
validated string for both the enabled and rejected CPU branches. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

open M0.Runtime.Allocation.Processors

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {start n : Nat}

/-- The two equality tests in usable_harts use immediates in the ELF. -/
def shortOkay (dt : File) (pos : Nat) : Bool :=
  pos+2 ≤ dt.size && Usable.pair (Dtb.byte dt pos) (Dtb.byte dt (pos+1)) == 0x6b6f

def okay (dt : File) (pos : Nat) : Bool :=
  pos+4 ≤ dt.size && Usable.quartet (Dtb.byte dt pos) (Dtb.byte dt (pos+1))
    (Dtb.byte dt (pos+2)) (Dtb.byte dt (pos+3)) == 0x79616b6f

def statusAt (dt : File) (pos n : Nat) : Bool :=
  if n = 4 then okay dt pos else if n = 2 then shortOkay dt pos else false

def mmuAt (img : Image) (dt : File) (pos n : Nat) : Option Bool :=
  if n = 10 then
    if equalKey img dt pos Usable.noneKey 10 then some false
    else if differentKey img dt pos Usable.noneKey 10 then some true
    else none
  else some true

/-- Inspect a single text property, keeping a genuine node boundary
distinct from malformed data or a search that exceeded its fuel. -/
def inspectText (img : Image) (dt : File) (j : Nat) (key : PAddr) (width : Nat)
    (missing : Bool) (check : Nat → Nat → Option Bool) : Option Bool :=
  match seekKey img dt key width j (Fdt.word dt 36 / 4) with
  | none => none
  | some none => some missing
  | some (some pos) =>
    let start := Isa.dataPos dt pos
    let len := Node.Property.count dt pos
    if (len < 16 ∨ read (roBytes img) Ascii.maskOffset 8 = Ascii.mask) ∧
        string dt start len = true then check start (Fdt.propertyText dt start len).length
    else none

def status? (img : Image) (dt : File) (j : Nat) :=
  inspectText img dt j Usable.statusKey 6 true fun pos n => some (statusAt dt pos n)

def mmu? (img : Image) (dt : File) (j : Nat) :=
  inspectText img dt j Usable.mmuKey 8 false (mmuAt img dt)

theorem Files.statusAt (f : Files i img m) (lim : start+n ≤ dt.size) :
    Usable.Status i.config.ram (Node.blob pa dt :: m) (location pa start) n
      (Reloc.statusAt dt start n) := by
  have mapped := f.mapped
  unfold Reloc.statusAt
  split
  · rename_i eq
    subst n
    have head := f.atByte (start := start) 0 (by omega) rfl
    rw [show Ascii.idx 0 = 0#64 from rfl,BitVec.add_zero] at head
    simp only [okay,decide_eq_true (show start+4 ≤ dt.size by omega),Bool.true_and]
    exact .four (.bytes head (f.atByte (start := start) 1 (by omega) rfl)
      (f.atByte (start := start) 2 (by omega) rfl) (f.atByte (start := start) 3 (by omega) rfl))
  split
  · rename_i eq
    subst n
    have head := f.atByte (start := start) 0 (by omega) rfl
    rw [show Ascii.idx 0 = 0#64 from rfl,BitVec.add_zero] at head
    simp only [shortOkay,decide_eq_true (show start+2 ≤ dt.size by omega),Bool.true_and]
    exact .two (.bytes head (f.atByte (start := start) 1 (by omega) rfl))
  apply Usable.Status.other <;> intro eq <;>
    have h := congrArg BitVec.toNat eq <;>
    rw [Ascii.idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
  · change n = 4 at h
    omega
  change n = 2 at h
  omega

theorem Files.mmuAt (f : Files i img m) {yes : Bool} (lim : start+n ≤ dt.size)
    (ok : Reloc.mmuAt img dt start n = some yes) :
    Usable.Mode i.config (Node.blob pa dt :: m) (location pa start) n yes := by
  have mapped := f.mapped
  unfold Reloc.mmuAt at ok
  split at ok
  · rename_i eq
    subst n
    split at ok
    · rename_i same
      cases ok
      exact .compare (fun st => ⟨_,_,Compare.Equal.scan (f.equal (by omega) same st),rfl⟩)
    split at ok
    case isFalse => cases ok
    rename_i bad
    cases ok
    apply Usable.Mode.compare
    intro st
    obtain ⟨k,z,h,nz⟩ := f.different (by omega) bad st
    exact ⟨k,z,h,bne_iff_ne.mpr nz⟩
  cases ok
  apply Usable.Mode.other
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [Ascii.idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
  change n = 10 at h
  omega

def property (img : Image) (dt : File) (j : Nat) (q : PAddr) (n len : Nat) : Option Nat := do
  let pos ← findKey img dt q n j (Fdt.word dt 36 / 4)
  let start := Isa.dataPos dt pos
  if Node.Property.count dt pos = len ∧ start+len ≤ dt.size then some start else none

theorem Files.request (f : Files i img m) {j len : Nat} {q : PAddr}
    (hit : property img dt j q n len = some start) :
    Lookup.Request i.config (Node.blob pa dt :: m) pa dt j q (Ascii.idx n) (location pa start) len ∧
    start+len ≤ dt.size ∧ location pa start ≠ 0 := by
  obtain ⟨pos,index,h⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i ok
  cases h
  obtain ⟨key,search,_⟩ := f.search index
  exact ⟨⟨pos,key,search,rfl,ok.1⟩,ok.2,f.nonzero (Nat.le_trans (Nat.le_add_right _ _) ok.2)⟩

theorem Files.inspect (f : Files i img m) {j width : Nat} {key : PAddr} {missing yes : Bool}
    {check : Nat → Nat → Option Bool} (ok : inspectText img dt j key width missing check = some yes) :
    (Lookup.Absent i.config (Node.blob pa dt :: m) pa dt j key (Ascii.idx width) ∧ missing = yes) ∨
    ∃ pos size n, Lookup.Request i.config (Node.blob pa dt :: m) pa dt j key (Ascii.idx width)
        (location pa pos) size ∧ location pa pos ≠ 0 ∧
      AsStr.Value i.config.ram (Node.blob pa dt :: m) (location pa pos) size n ∧
      pos+n ≤ dt.size ∧ check pos n = some yes := by
  unfold inspectText at ok
  cases path : seekKey img dt key width j (Fdt.word dt 36 / 4) with
  | none => rw [path] at ok; cases ok
  | some hit =>
    rw [path] at ok
    cases hit with
    | none => exact .inl ⟨f.absent (beq_iff_eq.mpr path),Option.some.inj ok⟩
    | some pos =>
      dsimp only at ok
      split at ok
      case isFalse => cases ok
      rename_i valid
      obtain ⟨hi,txt⟩ := valid
      let size := Node.Property.count dt pos
      have fits : Isa.dataPos dt pos+size ≤ dt.size :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp txt).1
      have found : property img dt j key width size = some (Isa.dataPos dt pos) := by
        rw [property,findKey_iff.mpr path]
        simp only [bind,Option.bind]
        rw [ite_eq_left ⟨rfl,fits⟩]
      obtain ⟨req,_,nz⟩ := f.request found
      have wide : 16 ≤ size → read (roBytes img) Ascii.maskOffset 8 = Ascii.mask := by
        intro long
        exact hi.resolve_left (by unfold size at long; omega)
      exact .inr ⟨_,size,_,req,nz,f.value txt wide,
        Nat.le_trans (Nat.add_le_add_left (Fdt.propertyText_length _ _ _) _) fits,ok⟩

end M0.Runtime.Reloc
