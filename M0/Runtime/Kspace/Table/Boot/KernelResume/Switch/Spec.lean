import M0.Runtime.Kspace.Table.Boot.KernelResume.Activate.Spec

/-! The SATP write changes the supervisor configuration. Fetch this
instruction through the boot mapping and hand its translation resources
back unchanged. The continuation starts before either SFENCE.VMA. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Switch
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Activate (satpPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

abbrev row := Activate.write
def rows : Binary.Code := [(satpPC,row)]
abbrev fencePC := Activate.fencePC

def installed (c : MConf) (root : BitVec 44) : MConf :=
  { c with satp := PagingMode.sv48.satp root }

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

structure Configured (c : MConf) (root : BitVec 44) : Prop where
  hok : PagingMode.sv48.SConfKpt (GF := GF) c root false
  hmie : c.mie &&& ~~~c.mideleg = 0#64
  he : c.menvcfg = menvcfgS

variable [CurCtx]

/-- Supervisor instruction paths ending at a new machine configuration.
Both the executable image and its translation resource remain explicit. -/
def changes (cpu : CPU) (K : IProp GF) (c c' : MConf) (pc : PAddr) (P : IProp GF)
    (xs : Binary.Code) (pc' : PAddr) (Q : IProp GF) : Prop :=
  ∀ img : Image, Binary.codeOK phys img xs = true →
    Binary.windows phys img xs ∗ confCells cpu (DFrac.own 1) .Supervisor c ∗
    clockCells cpu ∗ pcIs cpu pc ∗ K ∗ P ∗ Binary.resumeAt K cpu c' pc' Q ⊢ wpLoop cpu

def contract (cpu : CPU) (K : IProp GF) (c : MConf) (s : State) (root : BitVec 44) : Prop :=
  changes cpu K c (installed c root) satpPC (s.own cpu) rows fencePC (s.own cpu)

end M0.Runtime.Kspace.Table.Boot.KernelResume.Switch
