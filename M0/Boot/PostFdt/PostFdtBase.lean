import M0.DeviceTree.Parser.RustFdtBase

/-! Physical slots used on the successful return from `Fdt::from_ptr`.
The return area and the copy passed to `Once<Fdt>` each occupy seven
doublewords. The synchronization word follows the stored FDT record. -/

namespace M0.Rust.PostFdt

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare

def copyPA : Addr := (KA.stackTop - 0x78)
def savePA : Addr := (KA.stackTop - 0xd8)
def globalPA : Addr := (KA.highPA KA.deviceTree)
def oncePA : Addr := (KA.highPA KA.deviceTree + 0x38)
def earlyPA : Addr := (KA.highPA KA.earlyInfo + 0x3070)

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def words (base : Addr) (n : Nat) (w : Nat → Addr) : IProp GF := iprop%
  [∗list] i ∈ List.range n,
    bytesPointsTo (base + BitVec.ofNat 64 (8 * i)) 8 (DFrac.own 1) (w i)

def status (pa : Addr) (w : BitVec 32) : IProp GF :=
  bytesPointsTo pa 4 (DFrac.own 1) w

end M0.Rust.PostFdt
