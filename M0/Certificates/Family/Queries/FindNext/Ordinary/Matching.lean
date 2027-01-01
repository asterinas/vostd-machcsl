import M0.Certificates.Family.Queries.FindNext.Ordinary.Spelling
import M0.Certificates.Family.Queries.FindNext.Ordinary.Mismatch
import M0.DeviceTree.Format.Find

/-! For an ELF key without '@', the two machine tests for a rejected
sibling agree with the source-level lookup on the exact DTB spelling. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Validate (Text writeReg branch)
open ByteScan (Storage Loop Result search preserve)

set_option maxHeartbeats 5400000
set_option maxRecDepth 65536


open Allocation.Processors.Compare (delta narrowed delta_nonzero)

variable {d : Data} {w : Window} {mask : Mask} {dt : File} {j n : Nat} {name : Fdt.Name}

private theorem bump (r : ByteCompare.Result) : response r.bump = response r := by
  cases r <;> rfl

private theorem compare_iff (p q : ByteCompare.Input) (n : Nat) :
    narrowed (response (ByteCompare.search d p q n)) = 0 ↔
      spelling (p.src.text d) p.pos n = spelling (q.src.text d) q.pos n := by
  induction n generalizing p q with
  | zero => exact iff_of_true rfl rfl
  | succ n ih =>
    rw [ByteCompare.search,spelling,spelling,List.cons.injEq]
    dsimp only
    change (_ ↔ (p.byte d).toNat = (q.byte d).toNat ∧ _)
    split
    · rename_i diff
      exact iff_of_false (delta_nonzero diff) (fun h => diff (BitVec.eq_of_toNat_eq h.1))
    rename_i same
    rw [iff_true_intro (congrArg BitVec.toNat (show p.byte d = q.byte d from Classical.byContradiction same)),true_and]
    split
    · subst n; exact iff_of_true rfl rfl
    rw [bump]
    exact ih (p.atOffset 1) (q.atOffset 1)

theorem mismatch_eq [Stack.Window] (key : Basic d w mask) (src : d.text = Dtb.byte dt)
    (h : Fdt.cstr dt (j+4) n = some name) (small : name.length < 2^64) :
    mismatch d w j (segment d j name.length) =
      !Fdt.Format.Library.matchesName (queryName d w) name := by
  apply (show ∀ a b : Bool, (a = false ↔ b = true) → a = !b from by decide)
  rw [mismatch,Bool.or_eq_false_iff,bne_eq_false_iff_eq,bne_eq_false_iff_eq,
    Fdt.Format.Library.matchesName,key.bare,ite_eq_right (by decide),beq_iff_eq,
    ←stem_bytes src h,difference,compare_iff]
  change (_ ∧ spelling d.text (j+4) w.key.width.toNat = queryName d w ↔ _)
  have bound := segment_le d j name.length
  have small' : segment d j name.length < 2^64 := by omega
  constructor
  · rintro ⟨len,equal⟩
    rw [len,natEq small'] at equal
    exact equal
  intro equal
  have len := congrArg List.length equal
  rw [queryName,spelling_len,spelling_len] at len
  refine ⟨BitVec.eq_of_toNat_eq ?_,?_⟩
  · rw [natEq small',len]
  rw [←len]
  exact equal

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
