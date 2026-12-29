import M0.Runtime.Early.Samples
import M0.Runtime.Early.EarlyResult
import M0.Runtime.Early.EarlyRoute
import MachCSL.URunRW

/-! The first successful call of Fdt::chosen. Only the selected bytes
of the ELF and QEMU device tree are fixed. The initial stack, scratch
registers, unused DTB bytes and previous stack contents are parameters.

The checker executes 24,103 instructions, including indirect returns and
the complete successful node search. The path uses 904 unique rows.
The auxiliary equality produced by kernel_rfl is checked by Lean. -/

namespace M0.Early

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private def samples : Samples := ⟨roTable,roName,dtStruct,dtStrings⟩
def sampledRO := samples.projectRO
def sampledDT := samples.projectDT
def inputOK := samples.matchesBytes

theorem sampled_eq (ro dt : Bytes) (h : inputOK ro dt = true) :
    sampledRO ro = ro ∧ sampledDT dt = dt :=
  samples.project_eq ro dt h

def callerPC : Addr := (rv_pc% KA.infoSlow [49])
def chosenReturn : Addr := (rv_pc% KA.infoSlow [67])

def chosenSites : List Site := callSites ++ replay Sites.all route

def chosenRows : Switch.Code := code (callSites ++ Sites.all.flatten)

theorem chosenCertificate (r : RegMap) (stack ro dt : Bytes) :
    observe callerPC
      ⟨startRegs r, startMem stack (sampledRO ro) (sampledDT dt)⟩
      chosenSites chosenReturn checkChosen =
      some (sharedMem (sampledRO ro) (sampledDT dt)) := by
  kernel_rfl

end M0.Early
