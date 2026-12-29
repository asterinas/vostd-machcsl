import M0.Certificates.Family.Transport

/-! Byte agreement on the guarded reads preserves the descriptor and
the symbolic initial states, including the reservation-map cursor. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Layout (src dt : File) : Prop where
  header : 40 ≤ (bank src).start
  within : (bank src).start + (bank src).size ≤ src.size
  size : dt.size = src.size
  bytes : ∀ j < src.size, (bank src).outside j 1 → dt.byte j = src.byte j

def sameLayout (src dt : File) : Bool :=
  decide (40 ≤ (bank src).start) && decide ((bank src).start + (bank src).size ≤ src.size) &&
    dt.size == src.size && (List.range src.size).all fun j =>
      decide ((bank src).outside j 1 → dt.byte j = src.byte j)

namespace Layout
variable {src dt : File}

theorem check (ok : sameLayout src dt = true) : Layout src dt := by
  simp only [sameLayout,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.mem_range] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

theorem byte (a : Layout src dt) (j : Nat) (out : (bank src).outside j 1) :
    dt.byte j = src.byte j := by
  by_cases lt : j < src.size
  · exact a.bytes j lt out
  · simp only [Binary.File.byte,a.size,ite_eq_right lt]

theorem octet (a : Layout src dt) (j : Nat) (out : (bank src).outside j 1) :
    Dtb.byte dt j = Dtb.byte src j := by rw [Dtb.byte,Dtb.byte,a.byte j out]

theorem word (a : Layout src dt) (j : Nat) (out : (bank src).outside j 4) :
    Fdt.word dt j = Fdt.word src j := by
  have eq (k : Nat) (hk : k < 4) := a.byte (j+k) (by unfold Hole.outside at *; omega)
  simp only [Fdt.word,Fdt.be,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]

theorem hdr (a : Layout src dt) (j : Nat) (hj : j+4 ≤ 40) :
    Fdt.word dt j = Fdt.word src j := a.word j (.inl (Nat.le_trans hj a.header))

theorem name (a : Layout src dt) (s : Child.Step) : s.name dt = s.name src := by
  rw [Child.Step.name,Child.Step.name,a.hdr 8 (by decide)]

end Layout

/-- Most input bytes are identical. Only a changed byte needs an
interval lookup, even when a device has many properties. -/
def matchesByte (h : Mask) (src dt : File) (j : Nat) :=
  dt.byte j == src.byte j || !decide (h.outside j 1)

theorem matchesByte_iff {h : Mask} {src dt : File} {j : Nat} :
    matchesByte h src dt j = true ↔ (h.outside j 1 → dt.byte j = src.byte j) := by
  by_cases eq : dt.byte j = src.byte j <;> simp [matchesByte,eq]

def agrees (h : Mask) (src dt : File) : Bool :=
  dt.size == src.size && (List.range 40).all (fun j => dt.byte j == src.byte j) &&
    (List.range src.size).all (matchesByte h src dt)

theorem Layout.agreement {src dt : File} (a : Layout src dt) (fields : List Hole) :
    Agreement ⟨bank src,fields⟩ src dt :=
  ⟨a.size,fun j hj => a.byte j (.inl (by have := a.header; omega)),fun j lt ok => a.bytes j lt ok.1⟩

namespace Agreement
variable {src dt : File} {h : Mask}

theorem check (ok : agrees h src dt = true) : Agreement h src dt := by
  simp only [agrees,matchesByte_iff,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

theorem refl (h : Mask) (src : File) : Agreement h src src :=
  ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem hdr (a : Agreement h src dt) (j : Nat) (hj : j+4 ≤ 40) :
    Fdt.word dt j = Fdt.word src j := by
  have eq (k : Nat) (hk : k < 4) := a.header (j+k) (by omega)
  simp only [Fdt.word,Fdt.be,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]

theorem octet (a : Agreement h src dt) (j : Nat) (lt : j < src.size) (out : h.outside j 1) :
    Dtb.byte dt j = Dtb.byte src j := by rw [Dtb.byte,Dtb.byte,a.bytes j lt out]

theorem ptr (a : Agreement h src dt) (j : Nat) : Child.ptr dt j = Child.ptr src j := by
  rw [Child.ptr,Child.ptr,a.hdr 8 (by decide)]

theorem len (a : Agreement h src dt) (j : Nat) : Child.len dt j = Child.len src j := by
  simp only [Child.len,Node.Property.available,a.hdr 36 (by decide)]

theorem name (a : Agreement h src dt) (s : Child.Step) : s.name dt = s.name src := by
  rw [Child.Step.name,Child.Step.name,a.hdr 8 (by decide)]

theorem chosen (a : Agreement h src dt) : Args.start dt = Args.start src := by
  simp only [Args.start,Args.initial,a.ptr,a.len]

theorem off (a : Agreement h src dt) : Reserve.off dt = Reserve.off src := by
  have eq (k : Nat) (hk : k < 4) : Dtb.byte dt (4*4+k) = Dtb.byte src (4*4+k) := by
    rw [Dtb.byte,Dtb.byte,a.header _ (by omega)]
  simp only [Reserve.off,Rust.Fdt.word,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),
    eq 3 (by decide)]

theorem reserve (a : Agreement h src dt) : Reserve.start dt = Reserve.start src := by
  simp only [Reserve.start,Reserve.left,a.size,a.off]

theorem child (a : Agreement h src dt) (f : Child.Frame) (s : Child.Step) :
    Child.start f s dt = Child.start f s src := by
  simp only [Child.start,a.ptr,a.len]

theorem record_eq (a : Agreement h src dt) : record dt = record src := by
  funext p op
  cases op <;> simp only [record,a.size,a.hdr 12 (by decide),a.hdr 32 (by decide)]

theorem enter_eq (a : Agreement h src dt) : Enter.extra dt = Enter.extra src := by
  funext p op
  cases op <;> simp only [Enter.extra,a.record_eq,a.hdr 8 (by decide),a.hdr 36 (by decide)]

theorem args_eq (a : Agreement h src dt) : Args.extra dt = Args.extra src := by
  funext p op
  cases op <;> simp only [Args.extra,a.enter_eq]

theorem feature_eq (a : Agreement h src dt) : Feature.featureExtra dt = Feature.featureExtra src := by
  funext p op
  cases op <;> simp only [Feature.featureExtra,a.enter_eq]

variable (a : Agreement h src dt) (img : Image)
include a

theorem args : Compatible h (Args.data img src) (Args.data img dt) :=
  ⟨a.size,rfl,rfl,a.args_eq,a.octet⟩

theorem memory : Compatible h (Discover.data img src) (Discover.data img dt) :=
  ⟨a.size,rfl,rfl,a.enter_eq,a.octet⟩

theorem initrd : Compatible h (Reserve.initData img src) (Reserve.initData img dt) :=
  ⟨a.size,rfl,rfl,a.args_eq,a.octet⟩

theorem features : Compatible h (Feature.data img src) (Feature.data img dt) :=
  ⟨a.size,rfl,rfl,a.feature_eq,a.octet⟩

theorem cpus : Compatible h (Enter.data src (roBytes img)) (Enter.data dt (roBytes img)) :=
  ⟨a.size,rfl,rfl,a.enter_eq,a.octet⟩

theorem iterator (w : Nat → Bool) :
    Compatible h (raw src (roBytes img) w) (raw dt (roBytes img) w) :=
  ⟨a.size,rfl,rfl,a.record_eq,a.octet⟩

end Agreement
end M0.Runtime.Reloc.Family
