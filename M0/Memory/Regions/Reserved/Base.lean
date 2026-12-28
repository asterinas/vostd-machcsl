import M0.Runtime.Early.Samples
import M0.Memory.Regions.Reserved.Data
import MachCSL.URunRW

/-! Reuse the earlier FDT blocks. The schedules may repeat a block, but
the ELF and the persistent instruction bytes are checked once per site. -/
namespace M0.Regions.Reserved
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3500000
set_option maxRecDepth 65536

def table := (Args.table ++ Search.Extra.all) ++ Sites.all
def extraRows := code Sites.all.flatten

private def samples : Samples := ⟨roTable,roNames,dtStruct,dtStrings⟩
def projectRO := samples.projectRO
def projectDT := samples.projectDT
def inputOK := samples.matchesBytes

theorem project_eq (ro dt : Bytes) (h : inputOK ro dt = true) :
    projectRO ro = ro ∧ projectDT dt = dt :=
  samples.project_eq ro dt h

def Certificate (a b : Point) (route : List Nat) : Prop :=
  ∀ (r : RegMap) (lo gap ro dt : Bytes),
    observe a.pc (a.seed r lo gap (projectRO ro) (projectDT dt))
      (replay table route) b.pc b.inspect = some (sharedMem (projectRO ro) (projectDT dt))

end M0.Regions.Reserved
