import M0.Certificates.Family.Uniform
import M0.Certificates.Family.Settings

/-! Combine a RAM bank, any batch of hart ID and timebase settings, and
an arbitrary enabled set. The resulting file is compatible by construction.
No byte comparison or execution check remains for these parameters. -/

namespace M0.Runtime.Reloc.Family
open MachCSL Feature Feature.Canonical

set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

variable {img : Image} {src dt : File}

theorem Agreement.agrees {h : Mask} (a : Agreement h src dt) : Family.agrees h src dt = true := by
  simp only [Family.agrees,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    decide_eq_true_eq]
  exact ⟨⟨a.size,a.header⟩,a.bytes⟩

/-- A template property, independent of the values of the edits. -/
def Editable (src : File) : Prop :=
  Edit.packed src ∧ 40 ≤ (bank src).start ∧ finish src ≤ src.size ∧ ordered src (offsets src)

instance (src : File) : Decidable (Editable src) := by
  unfold Editable Edit.packed
  infer_instance

def configure (src : File) (ram : RamBank) (settings : List (Setting src)) (enabled : Nat → Bool) :=
  edit enabled (Setting.applyAll ram settings) (offsets src)

theorem Uniform.configured (u : Uniform img src) (editable : Editable src)
    (ram : RamBank) (settings : List (Setting src)) (enabled : Nat → Bool) :
    Raw.compatible src (configure src ram settings enabled) = true := by
  obtain ⟨packed,lo,hi,order⟩ := editable
  have a : Agreement (scanMask src) src (Setting.applyAll ram settings) :=
    Setting.agreement ram settings lo hi true
  have bounds : Feature.Slots src (rounds src (offsets src)) := slots order
  have full := unchanged enabled a bounds
  rw [configure,edit_eq enabled _ src]
  refine Bool.and_eq_true_iff.mpr ⟨full.agrees,?_⟩
  rw [Raw.offsets_eq full u.parser,List.all_eq_true]
  intro i hi
  have sample := u.samples i hi (enabled i)
  rw [← positions_rounds src (offsets src)] at hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  have eq := readback enabled a packed (Setting.packed ram settings packed) bounds r hr
  simp only [hit,List.all_eq_true,List.mem_range,beq_iff_eq] at eq
  rw [Census.stringEq eq] at sample
  unfold Raw.encoded Raw.on
  rw [sample]
  cases enabled r.pos <;> rfl

end M0.Runtime.Reloc.Family
