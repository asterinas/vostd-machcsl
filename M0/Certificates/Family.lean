import M0.Certificates.Family.Variants
import M0.Certificates.Family.CpuEdit
import M0.Certificates.Family.Cpus
import M0.Safety.Launch

/-! One template certificate for replacements of the RAM tuple and variable CPU fields.
The ordinary launch checks apply to the new file, including its actual
bank, physical placement, hart selection and allocator geometry. -/

namespace M0.Runtime
open MachCSL LeanRV64D Reloc Metadata Iris

namespace Reloc.Family

/-- Extra geometry needed only when transporting a certificate across RAM edits. -/
structure TransferChecks (src : File) (children : Child.Schedule) : Prop where
  parser : parserLayout src = true
  cpus : cpuLayout src children = true
  header : 40 ≤ (bank src).start
  within : finish src ≤ src.size

structure Template (img : Image) (src : File) (harts : Nat)
    (masks : Feature.Masks := .reference) where
  cert : Certificate img src harts masks
  checks : TransferChecks src cert.route.children

variable {src dt : File} {img : Image} {harts : Nat} {masks : Feature.Masks}

def Template.instantiate (c : Template img src harts masks) (layout : Layout src dt) :
    Reloc.Certificate img dt harts :=
  c.cert.transfer layout (layout.offset c.checks.parser)
    ((layout.metadata_eq img harts c.checks.cpus).trans c.cert.cpuFile)

theorem Template.self (c : Template img src harts masks) : Layout src src :=
  ⟨c.checks.header,c.checks.within,rfl,fun _ _ _ => rfl⟩

/-- When constructing a DTB in Lean even the byte comparison is unnecessary. -/
theorem Template.layout (c : Template img src harts masks) (ram : RamBank) :
    Layout src (withBank src ram) := layout_withBank c.checks.header c.checks.within ram

def Template.forBank (c : Template img src harts masks) (ram : RamBank) :
    Reloc.Certificate img (withBank src ram) harts :=
  c.instantiate (c.layout ram)

end Reloc.Family

open Reloc.Family
variable [platform : Board] {dt src : File} {pa : PAddr} {fw hid harts : Nat} {img : Image}
    {a : Reset.Args} {masks : Feature.Masks} (c : Template img src harts masks)

variable [Reset.StubWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

include c in
theorem fromFamilyDevice (layout : Layout src dt) (linked : Linked img)
    (fits : deviceFits machine img dt pa fw hid harts = true) :
    SupervisorSafety (GF := GF) img dt pa fw hid :=
  fromCertifiedDevice (c.instantiate layout) linked fits

include c in
theorem fromFamilyStub (layout : Layout src dt) (linked : Linked img)
    (fits : stubFits machine img dt fw a harts = true) :
    ResetSafety (GF := GF) img dt fw a :=
  fromCertifiedStub (c.instantiate layout) linked fits

variable (cert : Family.Certificate img src harts)

/-- The target's enabled count is checked independently by discovery and
by the compiled CPU traversal. Only the scan certificate is needed here.
The RAM-only template's ordering of CPU nodes after memory is unnecessary. -/
theorem fromCpuDevice {target : Nat} (extra : List (Probe.Entry img))
    (ok : cert.supported extra dt target = true) (linked : Linked img)
    (fits : deviceFits machine img dt pa fw hid target = true) :
    SupervisorSafety (GF := GF) img dt pa fw hid :=
  fromCertifiedDevice (cert.reuseAny extra ok) linked fits

theorem fromCpuStub {target : Nat} (extra : List (Probe.Entry img))
    (ok : cert.supported extra dt target = true) (linked : Linked img)
    (fits : stubFits machine img dt fw a target = true) :
    ResetSafety (GF := GF) img dt fw a :=
  fromCertifiedStub (cert.reuseAny extra ok) linked fits

end M0.Runtime
