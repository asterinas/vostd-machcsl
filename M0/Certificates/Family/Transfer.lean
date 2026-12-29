import M0.Certificates.Family.Layout

/-! Recover the original certificate, with its original postconditions,
from the guarded runs and pure file checks. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {src dt : File} {img : Image} {n : Nat}
namespace Agreement

section
local instance : Stack.Window := Stack.Window.deep

theorem discover_ok {steps : Nat} (a : Agreement (scanMask src) src dt)
    (field : bankSignature dt = bankSignature src)
    (ok : discover img src steps = true) : Discover.check img dt steps = true := by
  unfold discover at ok
  unfold Discover.check
  split at ok
  · contradiction
  rename_i pc t eq
  rw [(a.memory img).run_ok eq]
  obtain ⟨pcEq,res⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨pcEq,decide_eq_true ?_⟩
  have ans := of_decide_eq_true res
  obtain ⟨location,widths⟩ := Prod.mk.inj field
  simp only [Discover.Answer,location,widths] at ans ⊢
  exact ans

theorem reservations_ok (a : Agreement (scanMask src) src dt) {k : Nat}
    (ok : reservations img src n k) : Reserve.Verified img dt n k := by
  rw [Reserve.Verified,a.off,a.size,a.reserve]
  exact ⟨ok.1,(a.memory img).assemble ok.2.1,(a.initrd img).assemble ok.2.2⟩
end

theorem enter_ok (a : Agreement (scanMask src) src dt) {r : Child.Route}
    (ok : enter img src r = true) :
    Enter.check img dt r.children.parent r.children.start r.lookupBlocks = true := by
  unfold enter at ok
  split at ok
  · contradiction
  rename_i pc t eq
  rw [Enter.check,(a.cpus img).run_ok eq]
  obtain ⟨pcEq,res⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨pcEq,decide_eq_true ?_⟩
  have ans := of_decide_eq_true res
  simp only [Enter.Answer,a.ptr,a.len] at ans ⊢
  exact ans

theorem child_ok (a : Agreement (scanMask src) src dt) {f : Child.Frame} {s : Child.Step}
    (ok : Family.child img src f s = true) : Child.check img dt f s = true := by
  unfold Family.child at ok
  split at ok
  · contradiction
  rename_i pc t eq
  rw [Child.check,a.child,(a.iterator img _).run_ok eq]
  obtain ⟨pcEq,res⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨pcEq,decide_eq_true ?_⟩
  have ans := of_decide_eq_true res
  simp only [Child.Answer,a.ptr,a.len,a.name] at ans ⊢
  exact ans

theorem verify (a : Agreement (scanMask src) src dt) {xs : List Child.Item} {first : Bool} {p pos k : Nat}
    (ok : walk img src xs first = true) (data : items img dt p n xs first pos k = true) :
    Child.verify img dt p n xs first pos k = true := by
  induction xs generalizing first pos k with
  | nil => exact data
  | cons x xs ih =>
    rw [walk,Bool.and_eq_true] at ok
    simp only [items,Bool.and_eq_true] at data
    rw [Child.verify,Bool.and_eq_true]
    refine ⟨?_,ih ok.2 data.2⟩
    rw [Child.Item.valid,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨Bool.and_eq_true_iff.mpr data.1.1,a.child_ok ok.1⟩,data.1.2⟩

end Agreement

/-- Keep the source traversal and replace only the CPU classifications.
Each classification is checked against the target file by metadata. -/
def classify (img : Image) (dt : File) (x : Child.Item) : Child.Item :=
  { x with kind := match x.kind with
    | .topology => .topology
    | .cpu _ => .cpu (acceptsCpu img dt x.step.props) }

def schedule (img : Image) (dt : File) (q : Child.Schedule) : Child.Schedule :=
  {q with items := q.items.map (classify img dt)}

theorem walk_classify (img : Image) (src dt : File) (xs : List Child.Item) (first : Bool) :
    walk img src (xs.map (classify img dt)) first = walk img src xs first := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,walk,walk,ih]; rfl

/-- Full traces remain admissible, including layouts outside the
reusable CPU patterns. -/
theorem FeatureProof.ofTrace {blocks : Nat}
    (tr : Trace (probeMask src) (Feature.data img src) Feature.Final Feature.start blocks) :
    FeatureProof img src blocks :=
  fun {_} a => Feature.verifiedOfTrace ((a.features img).assemble tr)

namespace Certificate

variable {expected : Feature.Masks} (c : Certificate img src n expected)

theorem probe_ok (a : Agreement (probeMask src) src dt) :
    Feature.Verified img dt c.features expected := c.probe a

/-- A new number of enabled CPUs may change the allocator path. The
target's count and each enabled or failed branch must be rechecked.
The ISA loop is supplied separately because it reads status itself. -/
def rebuild {target features : Nat} {masks : Feature.Masks} (a : Agreement (scanMask src) src dt)
    (field : bankSignature dt = bankSignature src)
    (xs : List Child.Item) (calls : walk img src xs true = true)
    (cpu : metadata img dt {c.route.children with items := xs} target = true)
    (isa : Feature.Verified img dt features masks) : Reloc.Certificate img dt target := by
  let route := {c.route with children := {c.route.children with items := xs}}
  refine ⟨c.args,c.memoryBlocks,c.reserved,c.initrd,features,route,?_,a.discover_ok field c.ram,
    a.reservations_ok c.tables,c.globals,masks,isa,?_⟩
  · rw [Args.Verified,a.chosen]
    letI : Stack.Window := .whole
    exact (a.args img).assemble c.chosen
  · rw [Child.Route.valid,Bool.and_eq_true]
    exact ⟨a.enter_ok c.cpus,a.verify calls cpu⟩

/-- The original file needs no layout comparison or parser transport. -/
def forSource : Reloc.Certificate img src n :=
  c.rebuild (Agreement.refl _ _) rfl _ c.children c.cpuFile (c.probe_ok (Agreement.refl _ _))

def transfer (a : Layout src dt)
    (field : bankSignature dt = bankSignature src)
    (cpu : metadata img dt c.route.children n = true) : Reloc.Certificate img dt n :=
  c.rebuild (a.agreement _) field _ c.children cpu (c.probe_ok (a.agreement _))

def reconfigure {target features : Nat} {masks : Feature.Masks} (a : Agreement (scanMask src) src dt)
    (field : bankSignature dt = bankSignature src)
    (cpu : metadata img dt (schedule img dt c.route.children) target = true)
    (isa : Feature.Verified img dt features masks) : Reloc.Certificate img dt target :=
  c.rebuild a field _ (by rw [walk_classify]; exact c.children) cpu isa

end Certificate
end M0.Runtime.Reloc.Family
