import M0.Runtime.Kspace.Table.Replenish.Local
import M0.Runtime.Kspace.Table.Replenish.Global

/-! The local count scan determines which allocator to use. Both
branches reach the same balance routine with the actual return tag.
The global fallback is allowed to run out of memory. -/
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

def takeRows := rows ++ (localRows ++ globalRows)

def Outcome (img : Image) (b : BootConfig) (s t : State) (root : PAddr) (d : Nat)
    (old : PAddr) (y : View) :=
  ∃ u r q, Prior img b s u root d old y r q ∧
    if order y < 18 then Taken b u t d y q else Fallback b u t d y q

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem take (h : Input img b s root d old y) (deep : 432 ≤ d)
    (cap : y.g.source.toNat + 32 ≤ 2^63 - 1) (elf : Finish.ImageOK img) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.allocator
      (s.own cpu) takeRows KA.poolBalance (t.own cpu) ∧ Outcome img b s t root d old y := by
  obtain ⟨u,first,found⟩ := run (rsw := rsw) cpu hc image p h
  obtain ⟨r,q,state⟩ := prior h found deep cap elf
  change Binary.path _ _ _ _ _ _ _ (if order y < 18 then Select.foundPC else Miss.Return.entry)
    _ at first
  by_cases hit : order y < 18
  · rw [ite_eq_left hit] at first
    obtain ⟨t,last,done⟩ := takeLocal (rsw := rsw) cpu hc image p cov ram state hit
    exact ⟨t,first.append (Replay.Program.embedTransition last (List.subset_append_left ..)),
      u,r,q,state,by rw [ite_eq_left hit]; exact done⟩
  rw [ite_eq_right hit] at first
  obtain ⟨t,last,done⟩ := takeGlobal (rsw := rsw) cpu hc image p cov ram state
  exact ⟨t,first.append (Replay.Program.embedTransition last (List.subset_append_right ..)),
    u,r,q,state,by rw [ite_eq_right hit]; exact done⟩

end M0.Runtime.Kspace.Table.Replenish
