import M0.Runtime.Metadata.Borrow.Entry
import M0.Runtime.Metadata.Borrow.Proof

/-! Apply the linked closure-call contract at the live descriptor exit,
with arbitrary allocator contents and the post-service configuration. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Node (frame)
open Descriptor (Done Resume)
open Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {s : State} {cfg : MConf} {b : BootConfig} {m : Memory} {q : RegMap} {ys xs : Bytes}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (h : Ready s) :
    (contract (GF := GF) cpu s).Valid phys (T cpu) cpu cfg := by
  obtain ⟨t,exec,post⟩ := run h
  have path := Early.run_pathIn bank cpu cfg hc _ _ _ _ _ exec
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence path
  · iintro H; iexact H
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

theorem fromDescriptors (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (p : Plan b)
    (pre : Resume b (frame q ys m)) (post : Done b (frame q ys m) xs s) :
    path (GF := GF) cpu cfg Descriptor.exitPC (s.own cpu)
      (Early.code sites) guardPC iprop(∃ t : State, ⌜Post s t⌝ ∗ t.own cpu) :=
  valid cpu hc bank (stackAtExit p pre post).1

end M0.Runtime.Metadata.Borrow
