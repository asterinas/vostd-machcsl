import M0.Runtime.Kspace.Pool.Transfer.Caller.Proof
import M0.Runtime.Kspace.Pool.Transfer.Caller.Coverage

/-! Instantiate the caller with any two verified pool operations.
The machine path returns to the address in the original ra. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {p : Program GF} {α : Type} {w : Model α}
    {x y : α} {d k : Nat} {s : State}

theorem run (m : Machine p w) (h : Ready w x d k s) (eval : Eval w x k y) :
    ∃ t, Binary.path phys p.token p.cpu p.cfg Transfer.entry (s.own p.cpu)
      p.code (jumpPc (s.regs.get 1)) (t.own p.cpu) ∧ Post w y d s t := by
  obtain ⟨t,path,done⟩ := proof m eval (.first h) h.room h.small
  exact ⟨t,path,done.regs,done.effect,done.holds⟩

theorem valid (m : Machine p w) (h : Ready w x d k s) (eval : Eval w x k y) :
    (contract p w y d s).Valid phys p.token p.cpu p.cfg := by
  obtain ⟨t,path,done⟩ := run m h eval
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact done

end M0.Runtime.Kspace.Pool.Transfer.Caller
