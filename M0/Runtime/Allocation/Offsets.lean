import M0.Code.Image
import M0.Code.InitImage

/-! Locate fields within the doublewords copied by the CPU-local initializer.
The transfer proofs separately check the alignment and width of each field. -/
namespace M0.Runtime.Allocation

def apHartWord : Nat := (KA.apHartId - KA.cpuLocal).toNat / 8
def flushWord : Nat := (KA.flushOps + 16 - KA.cpuLocal).toNat / 8
def cpuWord : Nat := (KA.currentCpu - KA.cpuLocal).toNat / 8
def cpuPart : Nat := (KA.currentCpu - KA.cpuLocal).toNat % 8

end M0.Runtime.Allocation
