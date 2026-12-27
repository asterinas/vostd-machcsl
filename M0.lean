import M0.Runtime.Reloc.Family.Settings
import M0.Runtime.Reloc.Family.Choices
import M0.Runtime.Reloc.Family.Reuse
import M0.Runtime.Reloc.Family.FromFile
import M0.Runtime.Reloc.Family.Choices.Launch
import M0.Runtime.Reloc.Family.Queries.Cost
import M0.Runtime.Reloc.Placement
import M0.Runtime.Reloc.Proposals
import M0.Runtime.Reloc.Pattern
import M0.Runtime.Reloc.Pattern.Discovery
import M0.Runtime.Reloc.Pattern.Sweep
import M0.Runtime.Reloc.Processor
import M0.Runtime.Geometry.ParserInput
import M0.Runtime.Node.ChildUtf8
import M0.Runtime.Node.Validated
import M0.Runtime.Metadata.Survey
import M0.Runtime.Geometry.Normalize
import M0.Runtime.Geometry.PoolBoot
import M0.Runtime.Metadata.DescriptorPath
import M0.Runtime.Metadata.DescriptorAccess
import M0.Runtime.Allocation.CountState
import M0.Runtime.Node.Named
import M0.Runtime.Ascii.File
import M0.Runtime.Necessary
import M0.FrameMeta.Pages
import M0.Publish
import M0.Dtb
import M0.FdtBoot
import MachCSL.BootMemory
import MachCSL.DecodeBridge
import MachCSL.WpAluFile

/-! Bridge the checked entry word to the Iris decoder and the register-file
execution rule. No initialized kernel stack or trap handler is needed. -/

namespace M0
open MachCSL LeanRV64D Iris

def auipcT0 : instruction := .UTYPE (0#20, .Regidx 5#5, .AUIPC)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

/-- The decode rule uses the actual word from the loaded image. The execute
rule works for arbitrary GPR contents. Fetch has already advanced nextPC.
The Sail cycle check below the ELF importer also checks PC retirement. -/
theorem entry_rule (img : Image) (hw : img.word img.entry = 0x00000297#32)
    (cpu : CPU) (dq : DFrac) (c : MConf) (R : RegMap) :
    let pc := BitVec.ofNat 64 img.entry
    decodesAll32 (GF := GF) (img.word img.entry) auipcT0 ∧
    execSpecPP (GF := GF) cpu dq .Supervisor c .Supervisor c auipcT0
      pc (pc + 4#64) (pc + 4#64) (gprFile cpu R) (gprFile cpu (R.set 5#5 pc)) := by
  intro pc
  constructor
  · rw [hw]
    apply decodesAll32_bridge <;> with_unfolding_all rfl
  · have h := execSpecF_auipc (GF := GF) cpu dq c pc (pc + 4#64) 0#20 5#5 (by decide) R
    rw [show BitVec.signExtend 64 (0#20 ++ 0#12) = 0#64 from rfl, BitVec.add_zero] at h
    exact h

end M0
