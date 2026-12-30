import M0.Runtime.Kspace.Table.Replenish.Take

/-! The register values at balance depend on the two free lists and
the runtime CPU count. No specific board, list length or load address
determines the direction. -/
namespace M0.Runtime.Kspace.Table.Replenish
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}
open Pool.Transfer.Pools (View)
variable {y : View} {f : Bytes} {regs : RegMap} {cnt : BitVec 16}
open Pool
variable {r₀ q : RegMap}
open Cache.Refill (poolSP)

/-- Choose the actual block from the first eligible list. -/
def localBlock (y : View) := (y.l.heads (order y)).headD 0

def selected (y : View) :=
  if order y < 18 then localBlock y else Serve.block y.g 3

def available (y : View) := order y < 18 ∨ Serve.granted y.g 3
instance (y : View) : Decidable (available y) := by unfold available; infer_instance

def localBalance (y : View) (d cpus : Nat) : Balance.Inputs :=
  ⟨Local.primary,poolSP d,Buddy.lock,2,BitVec.ofNat 32 cpus,y.g.amount,
    y.l.amount - Buddy.size 3⟩

def globalBalance (y : View) (d cpus : Nat) : Balance.Inputs :=
  ⟨Local.primary,poolSP d,Buddy.lock,0,BitVec.ofNat 32 cpus,Serve.amount y.g 3,y.l.amount⟩

def balance (y : View) (d cpus : Nat) :=
  if order y < 18 then localBalance y d cpus else globalBalance y d cpus

end M0.Runtime.Kspace.Table.Replenish
