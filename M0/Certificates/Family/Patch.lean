import M0.Certificates.Family.Configure

/-! Arbitrary fixed-width edits to properties skipped by the boot
lookups. A field is identified by its position and byte count in the
source, independent of its contents in the target. -/
namespace M0.Runtime.Reloc.Family
open MachCSL Feature Feature.Canonical

set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

variable {img : Image} {src dt : File}

namespace Payloads

structure Update (src : File) where
  field : Hole
  allowed : field ∈ fields src
  header : 40 ≤ field.start
  inside : field.start + field.size ≤ src.size
  value : Fin (256^field.size)

def Update.apply (x : Update src) (file : File) :=
  Edit.write file x.field.start x.field.size x.value

theorem Update.read (x : Update src) (packed : Edit.packed dt) (size : dt.size = src.size) :
    Fdt.be (x.apply dt) x.field.start x.field.size = x.value :=
  Edit.read_write packed _ _ _ (by rw [size]; exact x.inside) x.value.isLt

/-- Repeated assignments to a property are permitted. The head wins. -/
def patch (dt : File) (xs : List (Update src)) := xs.foldr Update.apply dt

theorem agreement (xs : List (Update src)) (status : Bool) :
    Agreement ⟨bank src,editableFields src status⟩ dt (patch dt xs) := by
  induction xs with
  | nil => exact Agreement.refl _ _
  | cons x xs ih => exact ih.write (List.mem_append_right _ x.allowed) x.header x.value

end Payloads

/-- The status bytes of a compatible file stay put. No instruction
observations or status branches need to be recomputed for these edits. -/
theorem Uniform.patched (u : Uniform img src) (ok : Raw.compatible src dt = true)
    (xs : List (Payloads.Update src)) :
    Raw.compatible src (Payloads.patch dt xs) = true := by
  obtain ⟨bytes,encoded⟩ := Bool.and_eq_true_iff.mp ok
  have a := Agreement.check bytes
  have b := Payloads.agreement (dt := dt) xs true
  have full : Agreement (scanMask src) src (Payloads.patch dt xs) :=
    ⟨b.size.trans a.size,fun j hj => (b.header j hj).trans (a.header j hj),
     fun j hj out => (b.bytes j (a.size.symm ▸ hj) out).trans (a.bytes j hj out)⟩
  refine Bool.and_eq_true_iff.mpr ⟨full.agrees,?_⟩
  rw [Raw.offsets_eq full u.parser,List.all_eq_true]
  rw [Raw.offsets_eq a u.parser,List.all_eq_true] at encoded
  intro i hi
  have hit := encoded i hi
  have clear := u.outside hi
  have c := Payloads.agreement (dt := dt) xs false
  have eq : Fdt.cstr (Payloads.patch dt xs) i 5 = Fdt.cstr dt i 5 :=
    Census.stringEq (fun j hj => c.byte _ (Mask.sub clear hj))
  simpa only [Raw.encoded,Raw.on,eq] using hit

private theorem editAgreement (lo : 40 ≤ (bank src).start) (hi : finish src ≤ src.size)
    (ram : RamBank) (xs : List (Setting src)) (ys : List (Payloads.Update src)) (status : Bool) :
    Agreement ⟨bank src,editableFields src status⟩ src
      (Payloads.patch (Setting.applyAll ram xs) ys) := by
  have a := Setting.agreement ram xs lo hi status
  have b := Payloads.agreement (dt := Setting.applyAll ram xs) ys status
  exact ⟨b.size.trans a.size,fun j hj => (b.header j hj).trans (a.header j hj),
    fun j hj out => (b.bytes j (a.size.symm ▸ hj) out).trans (a.bytes j hj out)⟩

theorem FixedStatuses.edits {n : Nat} {c : Certificate img src n} (cache : FixedStatuses c)
    (lo : 40 ≤ (bank src).start) (hi : finish src ≤ src.size)
    (ram : RamBank) (xs : List (Setting src)) (ys : List (Payloads.Update src)) :
    Certifies img (Payloads.patch (Setting.applyAll ram xs) ys) :=
  cache.file (editAgreement lo hi ram xs ys true) (editAgreement lo hi ram xs ys false)

end M0.Runtime.Reloc.Family
