import M0.Certificates.Family.Choices.Route
import M0.Certificates.Family.FromFile

/-! Boot an independently supplied file. The input predicate compares
unmodified bytes and reads status strings. All code, property lookup
and branch checks are performed once on the source layout. -/

namespace M0.Runtime.Reloc.Family
open MachCSL Feature Feature.Canonical

set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

namespace Raw

def label (b : Bool) := Fdt.ascii (if b then "okay" else "fail")

def on (dt : File) (i : Nat) := Fdt.cstr dt i 5 == some (label true)

def encoded (dt : File) (i : Nat) := Fdt.cstr dt i 5 == some (label (on dt i))

def count (dt : File) := ((offsets dt).filter (on dt)).length

/-- There are no instruction checks in this predicate. The mutable
payloads include RAM, hart IDs, timebase, status and the device fields
checked by the template's load guards. -/
def compatible (src dt : File) :=
  agrees (scanMask src) src dt && (offsets dt).all (encoded dt)

private theorem terminated {dt src : File} {i : Nat} {name : Fdt.Name}
    (a : Fdt.cstr dt i (name.length+1) = some name)
    (b : Fdt.cstr src i (name.length+1) = some name) :
    ∀ j < name.length+1, dt.byte (i+j) = src.byte (i+j) := by
  induction name generalizing i with
  | nil =>
    simp only [List.length_nil,Fdt.cstr] at a b
    split at a <;> simp_all
  | cons x xs ih =>
    rw [List.length_cons,Fdt.cstr] at a b
    dsimp only at a b
    split at a
    · cases a
    split at b
    · cases b
    obtain ⟨_,u,e⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨_,v,f⟩ := Option.map_eq_some_iff.mp b
    obtain ⟨left,rfl⟩ := List.cons.inj e
    obtain ⟨right,rfl⟩ := List.cons.inj f
    intro j hj
    cases j with
    | zero => exact left.trans right.symm
    | succ j =>
      rw [show i + (j+1) = i+1+j by omega]
      exact ih u v j (by simpa using hj)

variable {src dt : File} {i : Nat}

theorem hit_of_encoded (valid : encoded dt i = true)
    (sample : ∀ b, Fdt.cstr (paint src i b) i 5 = some (label b)) :
    hit src dt i (on dt i) = true := by
  have length : (label (on dt i)).length+1 = 5 := by cases on dt i <;> rfl
  have eq := terminated (name := label (on dt i)) (dt := paint src i (on dt i))
    (src := dt) (i := i) (by rw [length]; exact sample _) (by rw [length]; exact beq_iff_eq.mp valid)
  rw [length] at eq
  simpa only [hit,List.all_eq_true,List.mem_range,beq_iff_eq] using eq

theorem offsets_eq (a : Agreement (scanMask src) src dt)
    (parser : parserClear (scanMask src) src = true) : offsets dt = offsets src := by
  unfold offsets Canonical.positions
  rw [a.parse parser]

theorem positions_eq (src : File) : (Canonical.layout src).rounds.map Round.pos = offsets src :=
  positions_rounds src _

theorem supports {rs : List Round}
    (read : ∀ r ∈ rs, hit src dt r.pos (on dt r.pos) = true)
    (active : 0 < ((rs.map Round.pos).filter (on dt)).length) :
    rs.all (Round.supports src dt) && rs.any (Round.enabled src dt) := by
  rw [Bool.and_eq_true,List.all_eq_true,List.any_eq_true]
  constructor
  · intro r hr
    have h := read r hr
    unfold Round.supports Round.enabled
    cases e : on dt r.pos <;> rw [e] at h <;> simp [h]
  · obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos active)
    obtain ⟨mem,enabled⟩ := List.mem_filter.mp hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    exact ⟨r,hr,by simpa only [enabled,Round.enabled] using read r hr⟩

end Raw

end M0.Runtime.Reloc.Family
