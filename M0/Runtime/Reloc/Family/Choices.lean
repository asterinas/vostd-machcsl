import M0.Runtime.Reloc.Family.Census
import M0.Runtime.Reloc.Family.LoopLaunch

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
    ∃ (s : Selection machine (l.file on) pa fw hid) (ap : Nat),
      let k := ap+suffixBlocks s.input.config
      s.input.supervisorTo s.index img (s.input.formatPoint (GF := GF) s.index img k) ∧
        (∃ count, s.input.Result s.index img k count) ∧ s.input.CopiesFrom s.index img ap := by
  obtain ⟨s,_,_,_,size⟩ := deviceFits_iff.mp fits
  have active := l.activeOfCount on (size ▸ Nat.zero_lt_of_lt s.index.isLt)
  exact fromCertifiedDevice (l.certificate on c active cpu) linked fits

theorem fromChoicesStub (cpu : l.cpuCheck on c = true) (linked : Linked img)
    (fits : stubFits machine img (l.file on) fw a (l.harts on) = true) :
    ∃ (s : Selection machine (l.file on) a.blob fw a.hid.toNat) (ap : Nat),
      let k := ap+suffixBlocks s.input.config
      s.input.bootTo s.index a img (s.input.formatPoint (GF := GF) s.index img k) ∧
        (∃ count, s.input.Result s.index img k count) ∧ s.input.CopiesFrom s.index img ap := by
  obtain ⟨s,_,_,_,size⟩ := stubFits_iff.mp fits
  have active := l.activeOfCount on (size ▸ Nat.zero_lt_of_lt s.index.isLt)
  exact fromCertifiedStub (l.certificate on c active cpu) linked fits

end M0.Runtime
