import M0.Runtime.Kspace.Pool.Transfer.Pools.Proof
import M0.Runtime.Kspace.Pool.Transfer.Pools.Conservation
import M0.Runtime.Kspace.Pool.Transfer.Eval.Proof

/-! Close the transfer contract from the empty per-CPU cache. The
existence proof for the recursive schedule consumes a pure invariant
of the global lists, independently of all machine callbacks. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

theorem size : rows.length = 436 := by
  simp only [rows,List.length_append,Transfer.size.1,Global.size.1,LocalInsert.size.1]
  decide +kernel

variable {b : BootConfig} {g : Model} {s t : State} {d k : Nat} {y : View}

theorem Post.shared (post : Post b g s t d y) {q n v} (word : Word s.mem q n v)
    (ok : Shared q n := by decide +kernel) : Word t.mem q n v :=
  post.keep word ok

theorem Post.released (post : Post b g s t d y) {a : PAddr}
    (frame : Slot.Frame b a) (outside : ¬Success.Covered g a.toNat)
    (old : Insertion.Released b s.mem a) : Insertion.Released b t.mem a :=
  old.keep post.effect.toShape (post.copy frame outside)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc bank p cov ram

theorem complete (h : Ready b g s d k) (ok : Initial g) :
    ∃ y t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Transfer.entry
      (s.own cpu) rows (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post b g s t d y := by
  obtain ⟨y,steps,done⟩ := eval ok h.small
  exact ⟨y,run cpu hc bank p cov ram h steps done⟩

theorem valid (h : Ready b g s d k) (ok : Initial g) :
    ∃ y, (contract (GF := GF) cpu b g s d y).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨y,t,path,post⟩ := complete (rsw := rsw) cpu hc bank p cov ram h ok
  refine ⟨y,?_⟩
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Transfer.Pools
