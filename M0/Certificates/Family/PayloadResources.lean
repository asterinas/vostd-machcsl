import M0.Certificates.Family.Patch

/-! Transport the independent launch decoder across device payload
edits. Check the decoder's payload footprint on the template once.
Both the RAM tuple and the entire ordered list of enabled IDs survive. -/
namespace M0.Runtime.Reloc.Family.Payloads
open MachCSL

set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

def mask (src : File) : Mask := ⟨⟨0,0⟩, fields src⟩

def fixed (src : File) (node : Fdt.Node) (key : String) : Bool :=
  match node.get key with
  | none => true
  | some p => decide ((mask src).outside p.off p.len)

def protectedNode (src : File) (node : Fdt.Node) : Bool :=
  fixed src node "status" && fixed src node "mmu-type" &&
  fixed src node "device_type" && fixed src node "reg"

def protects (src : File) : Bool :=
  (Fdt.parse src).any fun t =>
    fixed src t.root "#address-cells" && fixed src t.root "#size-cells" &&
    fixed src t.cpus "#address-cells" && fixed src t.cpus "#size-cells" &&
    fixed src t.memory "reg" && t.children.all (protectedNode src)

variable {img : Image} {src dt other : File} {node : Fdt.Node} {key : String}

private theorem intact (xs : List (Update src)) :
    Agreement (mask src) dt (patch dt xs) := by
  induction xs with
  | nil => exact Agreement.refl _ _
  | cons x xs ih => exact ih.write x.allowed x.header x.value

section
variable (a : Agreement (mask src) dt other)
include a

private theorem cell (ok : fixed src node key = true) :
    Fdt.cell other node key = Fdt.cell dt node key := by
  unfold fixed at ok
  rw [Fdt.cell,Fdt.cell]
  cases eq : node.get key with
  | none => rfl
  | some p =>
    by_cases len : p.len = 4
    · simp only [eq,len] at ok
      simp only [bind,Option.bind,a.word p.off (of_decide_eq_true ok)]
    simp [len,guard]
    rfl

private theorem text (ok : fixed src node key = true) :
    Fdt.stringProp other node key = Fdt.stringProp dt node key := by
  unfold fixed at ok
  rw [Fdt.stringProp,Fdt.stringProp]
  cases eq : node.get key with
  | none => rfl
  | some p =>
    rw [eq] at ok
    exact Feature.Census.stringEq (fun j hj => a.byte _ (Mask.sub (of_decide_eq_true ok) hj))

private theorem ids (xs : List Fdt.Node) (ok : xs.all (protectedNode src) = true) :
    xs.filterMap (Fdt.hartId other) = xs.filterMap (Fdt.hartId dt) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have h := ok.1
    simp only [protectedNode,Bool.and_eq_true] at h
    have head : Fdt.hartId other x = Fdt.hartId dt x := by
      simp only [Fdt.hartId,text a h.1.1.1,text a h.1.1.2,text a h.1.2,cell a h.2]
    rw [List.filterMap_cons,List.filterMap_cons,head,ih ok.2]

private theorem decode (ok : protects src = true)
    (old : Fdt.parse dt = Fdt.parse src) (new : Fdt.parse other = Fdt.parse src) :
    Runtime.discover other = Runtime.discover dt := by
  unfold protects at ok
  obtain ⟨t,parse,h⟩ := (Option.any_eq_true _ _).mp ok
  simp only [Bool.and_eq_true] at h
  rw [Runtime.discover,Runtime.discover,old,new,parse,Option.bind_some,Option.bind_some,
    Fdt.resources,Fdt.resources,cell a h.1.1.1.1.1,cell a h.1.1.1.1.2,
    cell a h.1.1.1.2,cell a h.1.1.2,ids a _ h.2]
  have mem := h.1.2
  unfold fixed at mem
  cases eq : t.memory.get "reg" with
  | none => rfl
  | some p =>
    by_cases len : p.len = 16
    · simp only [eq,len] at mem
      have out : (mask src).outside p.off 16 := of_decide_eq_true mem
      have low : Fdt.be other p.off 8 = Fdt.be dt p.off 8 :=
        Edit.be_eq (fun j hj => a.byte _ (Mask.sub out (by omega)))
      have high : Fdt.be other (p.off+8) 8 = Fdt.be dt (p.off+8) 8 :=
        Edit.be_eq (fun j hj => by
          rw [Nat.add_assoc]
          exact a.byte _ (Mask.sub out (by omega)))
      simp only [bind,Option.bind,low,high]
    simp [len,guard]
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
