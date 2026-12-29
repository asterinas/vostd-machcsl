import M0.Certificates.Family.Patch

/-! Transport the independent launch decoder across device payload
edits. Check the decoder's payload footprint on the template once.
Both the RAM tuple and the entire ordered list of enabled IDs survive. -/
namespace M0.Runtime.Reloc.Family.Payloads
open MachCSL

set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

def mask (src : File) : Mask := ⟨⟨0,0⟩, fields src⟩

def protects (src : File) : Bool :=
  (Fdt.parse src).any fun t =>
    (mask src).fixed t.root "#address-cells" && (mask src).fixed t.root "#size-cells" &&
    (mask src).fixed t.cpus "#address-cells" && (mask src).fixed t.cpus "#size-cells" &&
    (mask src).fixed t.memory "reg" && t.children.all (mask src).hartFields

variable {img : Image} {src dt other : File}

theorem intact (xs : List (Update src)) :
    Agreement (mask src) dt (patch dt xs) := by
  induction xs with
  | nil => exact Agreement.refl _ _
  | cons x xs ih => exact ih.write x.allowed x.header x.value

section
variable (a : Agreement (mask src) dt other)
include a

theorem decode (ok : protects src = true)
    (old : Fdt.parse dt = Fdt.parse src) (new : Fdt.parse other = Fdt.parse src) :
    Runtime.discover other = Runtime.discover dt := by
  unfold protects at ok
  obtain ⟨t,parse,h⟩ := (Option.any_eq_true _ _).mp ok
  simp only [Bool.and_eq_true] at h
  rw [Runtime.discover,Runtime.discover,old,new,parse,Option.bind_some,Option.bind_some,
    Fdt.resources,Fdt.resources]
  have root : Fdt.widths other t.root = Fdt.widths dt t.root := by
    rw [Fdt.widths,Fdt.widths,a.cell h.1.1.1.1.1,a.cell h.1.1.1.1.2]
  rw [root,a.cell h.1.1.1.2,a.cell h.1.1.2,(a.harts _ h.2).1,(a.harts _ h.2).2]
  have mem := h.1.2
  unfold Mask.fixed at mem
  cases eq : t.memory.get "reg" with
  | none => rfl
  | some p =>
    cases width : Fdt.widths dt t.root with
    | none => rfl
    | some w =>
      by_cases len : p.len = w.length
      · simp only [eq,len] at mem
        have out : (mask src).outside p.off w.length := of_decide_eq_true mem
        obtain ⟨lo,hi⟩ := sameBankBytes (src := dt) (dt := other) (pos := p.off) w
          (fun _ hj => a.byte _ (Mask.sub out hj))
        simp only [bind,Option.bind,lo,hi]
      simp [guard,len]
      rfl

end

theorem resources (u : Uniform img src) (ok : Raw.compatible src dt = true)
    (safe : protects src = true) (xs : List (Update src)) :
    Runtime.discover (patch dt xs) = Runtime.discover dt :=
  decode (intact xs) safe
    ((Agreement.check (Bool.and_eq_true_iff.mp ok).1).parse u.parser)
    ((Agreement.check (Bool.and_eq_true_iff.mp (u.patched ok xs)).1).parse u.parser)

theorem size (dt : File) (xs : List (Update src)) : (patch dt xs).size = dt.size :=
  (intact xs).size

end M0.Runtime.Reloc.Family.Payloads
