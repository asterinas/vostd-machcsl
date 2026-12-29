import M0.Runtime.Metadata.Borrow.Mapping.Link

/-! The mapping checkpoint distinguishes successful completion from
two earlier call boundaries, without interpreting an error handler or
inventing a translation for an out-of-window physical address. -/
namespace M0.Runtime.Metadata.Borrow.Mapping
open MachCSL LeanRV64D M0.Early M0.Mapped Pools Allocation
open Iris Iris.BI Iris.ProofMode
open Reserve (Level)
open Captured (Live Supply FrameWrites)
set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

open Captured (directBytes pagePA target)
open Captured.Demand (total)
open Cursors (afterMetadata)

variable {b : BootConfig} {s u : State} {pc word : PAddr} {r : FreeRAM} {tree : Tree.Model}

def Enough (b : BootConfig) : Prop :=
  demand b * 4096 ≤ directBytes (afterMetadata b)

instance (b : BootConfig) : Decidable (Enough b) := by unfold Enough; infer_instance

theorem Stopped.boundary (stop : Stopped b pc r u) :
    Report.Word u.mem Report.alloc 4 0 ∧
    ((pc = Commit.panicPC ∧ u.regs.get 1 = Commit.unreachablePC ∧ u.regs.get 10 = Commit.location) ∨
     (pc = Commit.memsetPC ∧ ∃ (a : PAddr) (l : Level), linearLimit < a.toNat + 4096 ∧
       Memset.Args u.regs a (Commit.returnPC l) 4096)) := by
  obtain ⟨c,l,_,_,_,_,failed,rfl,x,_,alloc⟩ := stop
  refine ⟨alloc.unlocked,?_⟩
  cases hit : (c.step 4096).1 with
  | none => exact .inl ⟨by simp [Allocate.dest,Commit.dest,hit],alloc.panic hit⟩
  | some a =>
    have far : linearLimit < a.toNat + 4096 := by
      apply Nat.lt_of_not_le
      intro near
      have ok := Grow.child_eq.mpr ⟨hit,near⟩
      rw [failed] at ok
      contradiction
    exact .inr ⟨by simp [Allocate.dest,Commit.dest,hit],a,l,far,alloc.memset hit⟩

theorem Stopped.beforeEnd (stop : Stopped b pc r u) : pc ≠ Leaf.done := by
  rcases stop.boundary.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide +kernel

theorem Post.finished (post : Post b s r tree u) (ok : dest b = Leaf.done) :
    ∃ w, Policy s w ∧ complete b w (remaining b) r tree u := by
  obtain ⟨w,policy,reached⟩ := post
  rcases reached.result with ⟨_,yes⟩ | stopped
  · exact ⟨w,policy,yes⟩
  exact False.elim (stopped.beforeEnd ok)

theorem Post.interrupted (post : Post b s r tree u) (no : dest b ≠ Leaf.done) :
    Stopped b (dest b) r u := by
  obtain ⟨_,_,reached⟩ := post
  exact reached.result.resolve_left fun h => no h.1

theorem Post.mapped (post : Post b s r tree u) (room : Enough b)
    (p : Plan b) (coverage : Descriptor.covered b) :
    dest b = Leaf.done ∧ ∃ w, Policy s w ∧ Tree.Uniform b (total b) tree (Tree.contents b w) ∧
      ∀ j < Descriptor.pages b, Tree.lookup tree (target b j) =
        mkPte (Tree.ppn (pagePA b j)) (Tree.flags w) := by
  have done : dest b = Leaf.done := endpoint_full room
  obtain ⟨w,policy,i,stored,_,full⟩ := post.finished done
  have all := stored.mapped
  rw [full] at all
  exact ⟨done,w,policy,all,fun _ hi => all.descriptor p coverage ((Tree.loopBound p.valid).mp hi)⟩

end M0.Runtime.Metadata.Borrow.Mapping
