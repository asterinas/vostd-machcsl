import M0.Runtime.Kspace.Table.Cached.Spec
import M0.Runtime.Kspace.Table.Pages.Batch
import M0.Runtime.Kspace.Table.Clear.Available

/-! Remove pages in precisely the order used by successive calls.
The induction requires only disjoint, mapped, available pages. It is
independent of their order in physical memory. -/
namespace M0.Runtime.Kspace.Table.Cached
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}

def remainder (r : FreeRAM) : List PAddr → FreeRAM
  | [] => r
  | a :: xs => remainder (r.takeRange a 4096) xs

def charge (old : PAddr) (n : Nat) := old - BitVec.ofNat 64 (4096*n)

def finish (inv : Inventory) : Inventory :=
  ⟨remainder inv.pool inv.pending,[],inv.pending.reverse ++ inv.used,charge inv.count inv.pending.length⟩

theorem finish_cons (r : FreeRAM) (a : PAddr) (xs used : List PAddr) (old : PAddr) :
    finish ⟨r,a :: xs,used,old⟩ = finish ⟨r.takeRange a 4096,xs,a :: used,old-4096⟩ := by
  simp only [finish,remainder,List.reverse_cons,List.append_assoc,List.singleton_append,
    List.length_cons,charge,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add]
  congr 1
  rw [BitVec.add_comm,BitVec.sub_sub]
  rfl

def Disjoint (xs : List PAddr) := xs.Pairwise fun a z => apart a 4096 z 4096

theorem sequence [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (y : Pool.Transfer.Pools.View) (img : Image) (real : BootImage) (all : ∀ a ∈ xs, Fresh b root r a) (disjoint : Disjoint xs)
    (history : Refill.History := Refill.History.first b) :
    Loop.Sequence (supply (GF := GF) y img b root real history) ⟨r,xs,used,old⟩ xs
      (finish ⟨r,xs,used,old⟩) := by
  induction xs generalizing r used old with
  | nil =>
    have same : charge old 0 = old := BitVec.sub_zero _
    simp only [finish,remainder,List.reverse_nil,List.nil_append,List.length_nil,same]
    exact .nil
  | cons a xs ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp disjoint
    have first := all a (by simp)
    have unique : a ∉ xs := by
      intro mem
      have sep := head a mem
      unfold apart at sep
      omega
    have other : root ∉ xs :=
      fun mem => (all root (List.mem_cons_of_mem _ mem)).1 rfl
    rw [finish_cons]
    refine .cons (Take.pop first unique other) (ih ?_ rest)
    intro z hz
    obtain ⟨different,region,available⟩ := all z (List.mem_cons_of_mem _ hz)
    exact ⟨different,region,available.after_range (head z hz)⟩

end M0.Runtime.Kspace.Table.Cached
