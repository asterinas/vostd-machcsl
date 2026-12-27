import M0.Runtime.Reloc.Family.Variants
import M0.Runtime.Reloc.Family.CpuEdit
import M0.Runtime.Reloc.Family.Cpus
import M0.Runtime.Reloc.Launch

/-! One template certificate for replacements of the RAM tuple and variable CPU fields.
The ordinary launch checks apply to the new file, including its actual
bank, physical placement, hart selection and allocator geometry. -/

namespace M0.Runtime
open MachCSL LeanRV64D Reloc Metadata Iris

namespace Reloc.Family

structure Template (img : Image) (src : File) (harts : Nat) where
  cert : Certificate img src harts
  parser : parserLayout src = true
  cpus : cpuLayout src cert.route.children = true
  header : 40 ≤ (bank src).start
  within : finish src ≤ src.size

variable {src dt : File} {img : Image} {harts : Nat}

def Template.instantiate (c : Template img src harts) (layout : Layout src dt) :
    Reloc.Certificate img dt harts :=
  c.cert.transfer layout (layout.offset c.parser)
    ((layout.metadata_eq img harts c.cpus).trans c.cert.cpuFile)

theorem Template.self (c : Template img src harts) : Layout src src :=
  ⟨c.header,c.within,rfl,fun _ _ _ => rfl⟩

/-- When constructing a DTB in Lean even the byte comparison is unnecessary. -/
theorem Template.layout (c : Template img src harts) (ram : RamBank) :
    Layout src (withBank src ram) := layout_withBank c.header c.within ram

def Template.forBank (c : Template img src harts) (ram : RamBank) :
    Reloc.Certificate img (withBank src ram) harts :=
  c.instantiate (c.layout ram)

end Reloc.Family

open Reloc.Family
variable [platform : Board] {dt src : File} {pa : PAddr} {fw hid harts : Nat} {img : Image}
    {a : Reset.Args} (c : Template img src harts)

variable [Reset.StubWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

include c in
theorem fromFamilyDevice (layout : Layout src dt) (linked : Linked img)
    (fits : deviceFits machine img dt pa fw hid harts = true) :
    ∃ (s : Selection machine dt pa fw hid) (ap : Nat),
      let n := ap+suffixBlocks s.input.config
      s.input.supervisorTo s.index img (s.input.formatPoint (GF := GF) s.index img n) ∧
        (∃ count, s.input.Result s.index img n count) ∧ s.input.CopiesFrom s.index img ap :=
  fromCertifiedDevice (c.instantiate layout) linked fits

include c in
theorem fromFamilyStub (layout : Layout src dt) (linked : Linked img)
    (fits : stubFits machine img dt fw a harts = true) :
    ∃ (s : Selection machine dt a.blob fw a.hid.toNat) (ap : Nat),
      let n := ap+suffixBlocks s.input.config
      s.input.bootTo s.index a img (s.input.formatPoint (GF := GF) s.index img n) ∧
        (∃ count, s.input.Result s.index img n count) ∧ s.input.CopiesFrom s.index img ap :=
  fromCertifiedStub (c.instantiate layout) linked fits

variable (cert : Family.Certificate img src harts)

/-- The target's enabled count is checked independently by discovery and
by the compiled CPU traversal. Only the scan certificate is needed here.
The RAM-only template's ordering of CPU nodes after memory is unnecessary. -/
theorem fromCpuDevice {target : Nat} (extra : List (Probe.Entry img))
    (ok : cert.supported extra dt target = true) (linked : Linked img)
    (fits : deviceFits machine img dt pa fw hid target = true) :
    ∃ (s : Selection machine dt pa fw hid) (ap : Nat),
      let n := ap+suffixBlocks s.input.config
      s.input.supervisorTo s.index img (s.input.formatPoint (GF := GF) s.index img n) ∧
        (∃ count, s.input.Result s.index img n count) ∧ s.input.CopiesFrom s.index img ap :=
  fromCertifiedDevice (cert.reuseAny extra ok) linked fits

theorem fromCpuStub {target : Nat} (extra : List (Probe.Entry img))
    (ok : cert.supported extra dt target = true) (linked : Linked img)
    (fits : stubFits machine img dt fw a target = true) :
    ∃ (s : Selection machine dt a.blob fw a.hid.toNat) (ap : Nat),
      let n := ap+suffixBlocks s.input.config
      s.input.bootTo s.index a img (s.input.formatPoint (GF := GF) s.index img n) ∧
        (∃ count, s.input.Result s.index img n count) ∧ s.input.CopiesFrom s.index img ap :=
  fromCertifiedStub (cert.reuseAny extra ok) linked fits

end M0.Runtime
