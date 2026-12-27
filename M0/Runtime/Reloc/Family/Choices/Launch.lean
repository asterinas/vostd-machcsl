import M0.Runtime.Reloc.Family.Choices.Route
import M0.Runtime.Reloc.Family.FromFile
import M0.Runtime.Reloc.Family.Reuse

/-! Package the checks shared by all choices. After constructing the
family, the only input-specific launch check is deviceFits or stubFits. -/
namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D Metadata Iris

variable {img : Image} {src base : File} {n : Nat}

structure Selections (c : Certificate img src n) (base : File) where
  layout : CpuLayout img src base
  branches : layout.branches c = true

def LoopProof.selections? (proof : LoopProof img src) (c : Certificate img src n)
    (a : Agreement (scanMask src) src base) : Option (Selections c base) := do
  let layout ← proof.layout? a
  if h : layout.branches c = true then some ⟨layout,h⟩ else none

def FromFile.Ready.selections? (ok : FromFile.Ready img src)
    (a : Agreement (scanMask src) src base) : Option (Selections ok.certificate base) :=
  LoopProof.selections? ⟨Feature.Canonical.layout src,Feature.Canonical.sound ok.isa⟩ ok.certificate a

namespace Selections
variable {c : Certificate img src n} (s : Selections c base) (on : Nat → Bool)

theorem classified : s.layout.cpuCheck on c = true :=
  s.layout.cpuCheck_of_branches c s.branches on

variable [Board] [Reset.StubWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

theorem supervisor (linked : Linked img)
    (fits : deviceFits machine img (s.layout.file on) pa fw hid (s.layout.harts on) = true) :
    ∃ (t : Selection machine (s.layout.file on) pa fw hid) (ap : Nat),
      let k := ap+suffixBlocks t.input.config
      t.input.supervisorTo t.index img (t.input.formatPoint (GF := GF) t.index img k) ∧
        (∃ count, t.input.Result t.index img k count) ∧ t.input.CopiesFrom t.index img ap :=
  fromChoicesDevice s.layout on c (s.classified on) linked fits

theorem reset (linked : Linked img)
    (fits : stubFits machine img (s.layout.file on) fw a (s.layout.harts on) = true) :
    ∃ (t : Selection machine (s.layout.file on) a.blob fw a.hid.toNat) (ap : Nat),
      let k := ap+suffixBlocks t.input.config
      t.input.bootTo t.index a img (t.input.formatPoint (GF := GF) t.index img k) ∧
        (∃ count, t.input.Result t.index img k count) ∧ t.input.CopiesFrom t.index img ap :=
  fromChoicesStub s.layout on c (s.classified on) linked fits

end Selections
end M0.Runtime.Reloc.Family
