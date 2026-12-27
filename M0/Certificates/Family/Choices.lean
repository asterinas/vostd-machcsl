import M0.Certificates.Family.Census
import M0.Certificates.Family.LoopLaunch

/-! A checked correspondence between the parser's ordered CPU list and
the ISA loop. Both launch contracts derive the active count from the
choices. The placement and metadata predicates still inspect the file. -/

namespace M0.Runtime
open MachCSL LeanRV64D Reloc Metadata Iris

namespace Reloc.Family

structure CpuLayout (img : Image) (src base : File) where
  isa : LoopProof img src
  tree : Fdt.Tree
  resources : Resources
  source : Edit.packed src
  packed : Edit.packed base
  agreement : Agreement (scanMask src) src base
  parser : parserClear (scanMask src) src = true
  parsed : Fdt.parse src = some tree
  slots : Feature.Slots src isa.plan.rounds
  census : Feature.Census.layout src base isa.plan.rounds tree = true
  prior : Runtime.discover base = some resources

/-- A matching base may contain different memory and CPU properties.
The caller can prove agreement by the field update lemmas or byte checks. -/
def LoopProof.layout? {img : Image} {src base : File} (proof : LoopProof img src)
    (a : Agreement (scanMask src) src base) : Option (CpuLayout img src base) :=
  match h : Fdt.parse src, d : Runtime.discover base with
  | some tree, some resources =>
    let _ : Decidable (Edit.packed src) := by unfold Edit.packed; infer_instance
    let _ : Decidable (Edit.packed base) := by unfold Edit.packed; infer_instance
    if ok : Edit.packed src ∧ Edit.packed base ∧ parserClear (scanMask src) src = true ∧
        Feature.Slots src proof.plan.rounds ∧
        Feature.Census.layout src base proof.plan.rounds tree = true then
      some ⟨proof,tree,resources,ok.1,ok.2.1,a,ok.2.2.1,h,ok.2.2.2.1,ok.2.2.2.2,d⟩
    else none
  | _, _ => none

namespace CpuLayout
variable {img : Image} {src base : File} {n : Nat}
    (l : CpuLayout img src base) (on : Nat → Bool)

def file := Feature.assign on base l.isa.plan.rounds
def harts := ((l.isa.plan.rounds.map Feature.Round.pos).filter on).length
def ids := Feature.Census.ids base on l.tree.children
def Active := ∃ r ∈ l.isa.plan.rounds, on r.pos = true

theorem activeOfCount (nonempty : 0 < l.harts on) : l.Active on := by
  let selected := (l.isa.plan.rounds.map Feature.Round.pos).filter on
  have first : selected[0] ∈ selected := List.getElem_mem (by exact nonempty)
  obtain ⟨mem,yes⟩ := List.mem_filter.mp first
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
  exact ⟨r,hr,eq ▸ yes⟩

theorem decoded : Runtime.discover (l.file on) = some ⟨l.resources.ram,l.ids on⟩ ∧
    (l.ids on).length = l.harts on :=
  Feature.Census.discover on l.agreement l.source l.packed l.slots l.parser
    l.parsed l.census l.prior

def cpuCheck (c : Certificate img src n) :=
  metadata img (l.file on) (schedule img (l.file on) c.route.children) (l.harts on)

def certificate (c : Certificate img src n) (active : l.Active on)
    (cpu : l.cpuCheck on c = true) : Reloc.Certificate img (l.file on) (l.harts on) :=
  c.forStatuses l.isa on l.agreement l.source l.packed l.slots active l.parser cpu

end CpuLayout
end Reloc.Family

open Reloc.Family
variable [Board] {src base : File} {pa : PAddr} {fw hid n : Nat}
    {img : Image} {a : Reset.Args} [Reset.StubWindow] {hlc : HasLC}
    {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (l : CpuLayout img src base) (on : Nat → Bool) (c : Family.Certificate img src n)

theorem fromChoicesDevice (cpu : l.cpuCheck on c = true) (linked : Linked img)
    (fits : deviceFits machine img (l.file on) pa fw hid (l.harts on) = true) :
    SupervisorSafety (GF := GF) img (l.file on) pa fw hid := by
  obtain ⟨s,_,_,_,size⟩ := deviceFits_iff.mp fits
  have active := l.activeOfCount on (size ▸ Nat.zero_lt_of_lt s.index.isLt)
  exact fromCertifiedDevice (l.certificate on c active cpu) linked fits

theorem fromChoicesStub (cpu : l.cpuCheck on c = true) (linked : Linked img)
    (fits : stubFits machine img (l.file on) fw a (l.harts on) = true) :
    ResetSafety (GF := GF) img (l.file on) fw a := by
  obtain ⟨s,_,_,_,size⟩ := stubFits_iff.mp fits
  have active := l.activeOfCount on (size ▸ Nat.zero_lt_of_lt s.index.isLt)
  exact fromCertifiedStub (l.certificate on c active cpu) linked fits

end M0.Runtime
