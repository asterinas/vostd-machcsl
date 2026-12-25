import M0.RustFdtBase

/-! Physical slots used on the successful return from `Fdt::from_ptr`.
The return area and the copy passed to `Once<Fdt>` each occupy seven
doublewords. The synchronization word follows the stored FDT record. -/

namespace M0.Rust.PostFdt

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare

def copyPA : Addr := 0x80244f88
def savePA : Addr := 0x80244f28
def globalPA : Addr := 0x8028c1f0
def oncePA : Addr := 0x8028c228
def earlyPA : Addr := 0x8028f5b0

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def words (base : Addr) (n : Nat) (w : Nat → Addr) : IProp GF := iprop%
  [∗list] i ∈ List.range n,
    bytesPointsTo (base + BitVec.ofNat 64 (8 * i)) 8 (DFrac.own 1) (w i)

def status (pa : Addr) (w : BitVec 32) : IProp GF :=
  bytesPointsTo pa 4 (DFrac.own 1) w

end M0.Rust.PostFdt
