import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Search
import M0.Certificates.Family.Queries.FindNext.Ordinary.Key
import M0.DeviceTree.Parser.Bytes

/-! The length selected by split_once is exactly the byte count of the
stem in the source-level direct lookup. The spelling comes from the DTB and
the query component comes from read-only ELF bytes. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Validate (Text writeReg branch)
open ByteScan (Storage Loop Result search preserve)

set_option maxHeartbeats 5400000
set_option maxRecDepth 65536


variable {d : Data} {w : Window} {mask : Mask} {dt : File}
  {data : Bytes} {j k n : Nat} {name : Fdt.Name}

def spelling (data : Bytes) (j : Nat) : Nat → Fdt.Name
  | 0 => []
  | n+1 => (data j).toNat :: spelling data (j+1) n

theorem spelling_len (data : Bytes) (j n : Nat) : (spelling data j n).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [spelling,ih]

def queryName (d : Data) (w : Window) :=
  spelling (Storage.image.text d) w.key.path.toNat w.key.width.toNat

private theorem matchedByte (x : BitVec 8) :
    (Loop.split 64).test x = true ↔ x.toNat = 64 := by
  change ((64:PAddr) == x.setWidth 64) = true ↔ _
  rw [beq_iff_eq,← BitVec.toNat_inj]
  simp [Nat.mod_eq_of_lt (show x.toNat < 18446744073709551616 by omega),eq_comm]

private theorem plainKey {x : BitVec 8}
    (h : search data Loop.stem.test j n = .miss x) :
    (spelling data j n).contains 64 = false := by
  induction n generalizing j x with
  | zero => rfl
  | succ n ih =>
    rw [search] at h
    dsimp only at h
    split at h
    · contradiction
    rename_i ne
    have diff : (data j).toNat ≠ 64 := by
      intro eq
      have same := (matchedByte (data j)).mpr eq
      change ((64:PAddr) == (data j).setWidth 64) = true at same
      exact ne (beq_iff_eq.mpr (beq_iff_eq.mp same).symm)
    rw [spelling]
    split at h
    · subst n
      simp [spelling,Ne.symm diff]
    cases eq : search data Loop.stem.test (j+1) n with
    | hit i y => rw [eq] at h;contradiction
    | miss y =>
      have absent := ih eq
      simp at absent
      simp [Ne.symm diff,absent]

theorem Basic.bare [Stack.Window] (key : Basic d w mask) : (queryName d w).contains 64 = false :=
  plainKey key.plain.choose_spec

private theorem stem (data : Bytes) (j n : Nat) :
    spelling data j ((Memchr.first data j n).getD n) =
      (spelling data j n).takeWhile (· != 64) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [Memchr.forward,spelling]
    split
    · rename_i hit
      simp [spelling,(matchedByte _).mp hit]
    rename_i ne
    have diff := mt (matchedByte _).mpr ne
    have eq : ((Memchr.first data (j+1) n).map Nat.succ).getD (n+1) =
        (Memchr.first data (j+1) n).getD n + 1 := by
      cases Memchr.first data (j+1) n <;> rfl
    rw [eq,spelling,ih]
    simp [diff]

private theorem cstring (h : Fdt.cstr dt j n = some name) :
    spelling (Dtb.byte dt) j name.length = name := by
  induction n generalizing j name with
  | zero => contradiction
  | succ n ih =>
    rw [Fdt.cstr] at h
    dsimp only at h
    split at h
    · cases h;rfl
    obtain ⟨tail,read,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.length_cons,spelling,Reloc.byteNat,ih read]

theorem stem_bytes (src : d.text = Dtb.byte dt)
    (h : Fdt.cstr dt (j+4) n = some name) :
    spelling d.text (j+4) (segment d j name.length) = name.takeWhile (· != 64) := by
  have eq := stem d.text (j+4) name.length
  rw [show spelling d.text (j+4) name.length = name by rw [src,cstring h]] at eq
  exact eq

theorem segment_eq (src : d.text = Dtb.byte dt)
    (h : Fdt.cstr dt (j+4) n = some name) :
    segment d j name.length = (name.takeWhile (· != 64)).length := by
  rw [← stem_bytes src h,spelling_len]

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
