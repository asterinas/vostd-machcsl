import M0.Certificates.Family.PayloadResources
import M0.DeviceTree.Capacity

/-! Copy the skipped payloads of an independent target. Overlapping
fields are harmless because each update writes exactly the target
bytes in its interval. Only the source layout needs a bounds check. -/
namespace M0.Runtime.Reloc.Family
open MachCSL

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem byte_lt (dt : File) (i : Nat) : dt.byte i < 256 := by
  unfold Binary.File.byte
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

theorem bytes_of_be {dt other : File} {pos n : Nat}
    (eq : Fdt.be dt pos n = Fdt.be other pos n) :
    ∀ j < n, dt.byte (pos+j) = other.byte (pos+j) := by
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    have a := byte_lt dt (pos+n)
    have b := byte_lt other (pos+n)
    rw [Fdt.be,Fdt.be] at eq
    intro j hj
    by_cases last : j = n
    · subst j; omega
    exact ih (by omega) j (by omega)

namespace Payloads

def Copyable (src : File) : Prop :=
  ∀ x ∈ fields src, 40 ≤ x.start ∧ x.start + x.size ≤ src.size

instance (src : File) : Decidable (Copyable src) := by unfold Copyable; infer_instance

variable {src dt base : File}

def capture (dt : File) (ok : Copyable src) : List (Update src) :=
  (fields src).attach.map fun x =>
    ⟨x.val,x.property,(ok x.val x.property).1,(ok x.val x.property).2,
      ⟨Fdt.be dt x.val.start x.val.size,Fdt.be_lt _ _ _⟩⟩

private theorem packed (xs : List (Update src)) (hp : Edit.packed base) :
    Edit.packed (patch base xs) := by
  induction xs with
  | nil => exact hp
  | cons _ _ ih => exact Edit.packed_write ih _ _ _

private theorem copy_at (hp : Edit.packed base) (size : base.size = src.size)
    (xs : List (Update src)) (j : Nat)
    (read : ∀ x ∈ xs, x.value.val = Fdt.be dt x.field.start x.field.size)
    (hit : ∃ x ∈ xs, ¬ x.field.outside j 1) :
    (patch base xs).byte j = dt.byte j := by
  induction xs with
  | nil => simp at hit
  | cons x xs ih =>
    change (x.apply (patch base xs)).byte j = _
    by_cases touch : x.field.outside j 1
    · rw [Update.apply,Edit.outside _ _ _ _ _ (by unfold Hole.outside at touch; omega)]
      refine ih (fun y hy => read y (.tail _ hy)) ?_
      obtain ⟨y,hy,inside⟩ := hit
      rcases List.mem_cons.mp hy with rfl | h
      · contradiction
      exact ⟨y,h,inside⟩
    have eq := (x.read (packed xs hp) ((Payloads.size base xs).trans size)).trans
      (read x (.head _))
    unfold Hole.outside at touch
    have result := bytes_of_be eq (j-x.field.start) (by omega)
    rwa [show x.field.start+(j-x.field.start) = j by omega] at result

/-- Each byte in a payload is copied from the target. Elsewhere the
input file is preserved, even if it came from a different editor. -/
theorem capture_byte (hp : Edit.packed base) (size : base.size = src.size)
    (ok : Copyable src) (j : Nat) :
    (patch base (capture dt ok)).byte j =
      if (mask src).outside j 1 then base.byte j else dt.byte j := by
  split
  · rename_i outside
    have a : Agreement (mask src) base (patch base (capture dt ok)) := by
      generalize capture dt ok = xs
      induction xs with
      | nil => exact Agreement.refl _ _
      | cons x xs ih => exact ih.write x.allowed x.header x.value
    exact a.byte j outside
  · rename_i inside
    apply copy_at hp size
    · intro x hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      rfl
    · have someField : ¬ ∀ x ∈ fields src, x.outside j 1 :=
        fun missed => inside ⟨.inr (Nat.zero_le _),missed⟩
      obtain ⟨x,mem⟩ := Classical.not_forall.mp someField
      obtain ⟨hx,pos⟩ := Classical.not_forall.mp mem
      exact ⟨_,List.mem_map_of_mem (List.mem_attach (fields src) ⟨x,hx⟩),pos⟩

end Payloads
end M0.Runtime.Reloc.Family
