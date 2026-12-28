import M0.Certificates.Family
import M0.Certificates.Family.Canonical
import M0.Certificates.Family.Queries
import M0.Certificates.Checks.Discovery
import M0.Certificates.Checks.Search
import M0.Certificates.Checks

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
      let step := {s with stop := nextChild dt pos, blocks := form.blocks}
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
apply for every slot count. The three search equalities can be
derived from shared proofs using FileChecks.LayoutFits.ready. -/
structure Ready (img : Image) (dt : File) (p : Feature.Plan := Feature.Canonical.layout dt) : Prop where
  chosen : arguments img dt = true
  memory : Pattern.Discovery.guarded img dt = true
  room : (Reserve.off dt).toNat < dt.size
  tables : Queries.reservations img dt = true
  initrd : initramfs img dt = true
  globals : Globals.imageOK img = true
  isa : p.valid img dt
  stable : p.stable dt = true
  positions : p.rounds.map Feature.Round.pos = offsets dt
  cpus : Pattern.Search.guarded img dt (route dt) = true
  walk : Pattern.covered img dt (route dt).children.items true = true
  metadata : Family.metadata img dt (route dt).children (harts dt) = true

abbrev Reusable (dt : File) := TransferChecks dt (route dt).children

variable {img : Image} {dt : File} {p : Feature.Plan}

def Ready.certificate (ok : Ready img dt p) : Certificate img dt (harts dt) where
  args := (Queries.schedule dt .arguments).sum
  reserved := (Queries.schedule dt .reservations).sum
  initrd := (Queries.schedule dt .initramfs).sum
  features := p.blocks dt dt
  route := route dt
  chosen := args_ok ok.chosen
  memoryBlocks := Pattern.Discovery.count
  ram := (Pattern.Discovery.guarded_eq img dt).symm.trans ok.memory
  tables := tables_ok ok.room ok.tables ok.initrd
  globals := ok.globals
  probe := Feature.Plan.evidence ok.isa ok.stable
  cpus := (Pattern.Search.guarded_eq img dt _).symm.trans ok.cpus
  children := Pattern.covered_ok ok.walk
  cpuFile := ok.metadata

def Ready.template (ok : Ready img dt p) (layout : Reusable dt) : Template img dt (harts dt) :=
  ⟨ok.certificate,layout⟩

variable [platform : Board] [Reset.StubWindow]
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

theorem Ready.supervisor (ok : Ready img dt p) (linked : Linked img)
    (fits : deviceFits machine img dt pa fw hid (harts dt) = true) :
    SupervisorSafety (GF := GF) img dt pa fw hid :=
  fromCertifiedDevice ok.certificate.forSource linked fits

theorem Ready.reset (ok : Ready img dt p) (linked : Linked img)
    (fits : stubFits machine img dt fw a (harts dt) = true) :
    ResetSafety (GF := GF) img dt fw a :=
  fromCertifiedStub ok.certificate.forSource linked fits

end Reloc.Family.FromFile
end M0.Runtime
