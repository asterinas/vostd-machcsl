import M0.Runtime.Reloc.Family
import M0.Runtime.Reloc.Family.Canonical
import M0.Runtime.Reloc.Family.Queries
import M0.Runtime.Reloc.Pattern.Discovery
import M0.Runtime.Reloc.VirtRoute

/-! Derive a boot certificate from checks of an ELF and a DTB. The
caller supplies neither branch plans, instruction counts, a processor
schedule nor intermediate states. Unsupported shapes can still use
the more general trace-based interface. -/
namespace M0.Runtime
open MachCSL LeanRV64D Reloc Metadata Iris

namespace Reloc.Family.FromFile
open Queries Feature.Canonical

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Derive child boundaries from the ordered file nodes. Every length,
cursor, processor classification and terminal token is checked below. -/
def children (dt : File) : Nat → List Fdt.Node → List Child.Item
  | _, [] => []
  | pos, node :: rest =>
    let s : Child.Step := ⟨parent dt,pos,0,node.name.length,0⟩
    if node.named "cpu" then
      let form := (Pattern.Form.ofLength s.length).getD .one
      let step := {s with stop := pos+400, blocks := form.blocks}
      ⟨step,.cpu (Fdt.hartId dt node).isSome⟩ :: children dt step.stop rest
    else
      let step := Pattern.Topology.candidate dt s
      ⟨step,.topology⟩ :: children dt step.stop rest

def route (dt : File) : Child.Route :=
  let nodes := ((Fdt.parse dt).map Fdt.Tree.children).getD []
  ⟨Pattern.Search.count,⟨parent dt,firstChild dt,children dt (firstChild dt) nodes⟩⟩

def harts (dt : File) :=
  ((route dt).children.items.map (fun x => x.kind.delta)).sum

/-- Each field can be checked independently. The same obligations
apply for every slot count. Instructions are still checked in the
three paths between the CPU loops. -/
structure Ready (img : Image) (dt : File) : Prop where
  chosen : arguments img dt = true
  memory : Pattern.Discovery.fits img dt = true
  room : (Reserve.off dt).toNat < dt.size
  tables : Queries.reservations img dt = true
  initrd : initramfs img dt = true
  globals : Globals.imageOK img = true
  isa : accepts img dt (offsets dt) = true
  stable : (Feature.Canonical.layout dt).stable dt = true
  cpus : Pattern.Search.fits img dt (parent dt) (firstChild dt) Pattern.Search.count = true
  walk : Pattern.covered img dt (route dt).children.items true = true
  metadata : Family.metadata img dt (route dt).children (harts dt) = true
  parser : parserLayout dt = true
  slots : cpuLayout dt (route dt).children = true
  header : 40 ≤ (bank dt).start
  within : finish dt ≤ dt.size

variable {img : Image} {dt : File}

def Ready.certificate (ok : Ready img dt) : Certificate img dt (harts dt) where
  args := (Queries.schedule dt .arguments).sum
  reserved := (Queries.schedule dt .reservations).sum
  initrd := (Queries.schedule dt .initramfs).sum
  features := blocks dt dt (offsets dt)
  route := route dt
  chosen := args_ok ok.chosen
  ram := Pattern.Discovery.fits_ok ok.memory
  tables := tables_ok ok.room ok.tables ok.initrd
  globals := ok.globals
  probe := by
    rw [blocks_eq]
    exact Feature.Plan.evidence (sound ok.isa) ok.stable
  cpus := Pattern.Search.fits_ok ok.cpus
  children := Pattern.covered_ok ok.walk
  cpuFile := ok.metadata

def Ready.template (ok : Ready img dt) : Template img dt (harts dt) :=
  ⟨ok.certificate,ok.parser,ok.slots,ok.header,ok.within⟩

variable [platform : Board] [Reset.StubWindow]
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

theorem Ready.supervisor (ok : Ready img dt) (linked : Linked img)
    (fits : deviceFits machine img dt pa fw hid (harts dt) = true) :
    ∃ (s : Selection machine dt pa fw hid) (ap : Nat),
      let n := ap+suffixBlocks s.input.config
      s.input.supervisorTo s.index img (s.input.formatPoint (GF := GF) s.index img n) ∧
        (∃ count, s.input.Result s.index img n count) ∧ s.input.CopiesFrom s.index img ap :=
  fromFamilyDevice ok.template ok.template.self linked fits

theorem Ready.reset (ok : Ready img dt) (linked : Linked img)
    (fits : stubFits machine img dt fw a (harts dt) = true) :
    ∃ (s : Selection machine dt a.blob fw a.hid.toNat) (ap : Nat),
      let n := ap+suffixBlocks s.input.config
      s.input.bootTo s.index a img (s.input.formatPoint (GF := GF) s.index img n) ∧
        (∃ count, s.input.Result s.index img n count) ∧ s.input.CopiesFrom s.index img ap :=
  fromFamilyStub ok.template ok.template.self linked fits

end Reloc.Family.FromFile
end M0.Runtime
