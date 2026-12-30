import M0.Runtime.Kspace.Table.AllocEntry.Success.Post
import MachCSL.Binary.Bind

/-! The successful callback supplies a single frame and restores the
entry caller. Claim and zero it, acquire its lock, encode and install
the new pointer, increase the parent count and return to the loop.
Both page contents are returned to the client as separate resources. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Success
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2300000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} {b : BootConfig}
    {s t u v w : State} {root a : PAddr} {d i : Nat} {l : BitVec 8} {n : BitVec 16}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc image p cov ram

/-- Claim, clear and lock the supplied page before using the parent's
entry representation. The input contents may be arbitrary. -/
theorem startFromRequest (request : Claimed.Input b t a d l)
    (childRegion : Memset.Region b.ram a 4096) (g : Bytes) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg allocReturn
      iprop(t.own cpu ∗ block a 4096 g) prefixRows lockReturn
      (iprop% ∃ v : State, ⌜Fresh b t v a d l⌝ ∗ v.own cpu ∗ block a 4096 (fun _ => 0)) := by
  obtain ⟨u,claim,post⟩ := Claimed.run (rsw := rsw) cpu hc image p cov ram request
  have init := Zero.fromClaim (rsw := rsw) cpu hc image p cov ram request.frame childRegion post g
  apply ((claim.frame (block a 4096 g)).append init).consequence .rfl
  iintro ⟨%v,%held,Hv,Ha⟩
  obtain ⟨x,lock,free⟩ := held
  iexists v
  iframe Hv Ha
  ipureintro
  exact ⟨u,x,post,lock,free⟩

theorem prepare (h : Input b s t root a d i l n) (g : Bytes) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg allocReturn
      iprop(t.own cpu ∗ block a 4096 g) prefixRows lockReturn
      (iprop% ∃ v : State, ⌜Fresh b t v a d l⌝ ∗ v.own cpu ∗ block a 4096 (fun _ => 0)) :=
  startFromRequest cpu hc image p cov ram h.request h.childRegion g

theorem pointerFromRequest (request : Claimed.Input b t a d l)
    (mapped : a.toNat + 4096 ≤ linearLimit) (lower : 16 ≤ d) (fresh : Fresh b t v a d l) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg lockReturn
      (v.own cpu) EncodeChild.rows reprReturn
      iprop(∃ w : State, ⌜Packed b t w a d l⌝ ∗ w.own cpu) := by
  intro code ok
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨Hr,Hm⟩,HΦ⟩
  ihave %args := argumentsFromRequest (hlc := hlc) (GF := GF) p request mapped lower fresh $$ Hm
  have path := EncodeChild.valid (rsw := rsw) cpu hc image p cov ram args code ok
  dsimp only [EncodeChild.contract,Binary.resumeAt,State.own] at path
  iapply path
  iframe Hw Hc Hclk Hp HT Hr Hm
  iintro Hc Hclk Hp HT ⟨%w,%done,Hw⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists w
  iframe Hw
  ipureintro
  exact ⟨v,fresh,done⟩

theorem pointer (h : Input b s t root a d i l n) (fresh : Fresh b t v a d l) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg lockReturn
      (v.own cpu) EncodeChild.rows reprReturn
      iprop(∃ w : State, ⌜Packed b t w a d l⌝ ∗ w.own cpu) :=
  pointerFromRequest cpu hc image p cov ram h.request h.childRegion.mapped h.lower fresh

theorem finish (h : Input b s t root a d i l n) (packed : Packed b t w a d l) (f : Bytes) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg reprReturn
      iprop(w.own cpu ∗ (block a 4096 (fun _ => 0) ∗ block root 4096 f))
      (installRows ++ leaveRows) (jumpPc (s.regs.get 1))
      (iprop% ∃ u : State, ⌜Returned b s u root a d n ∧ Effect b root a d t.mem u.mem⌝ ∗
        u.own cpu ∗ block root 4096 (updated f i a) ∗ block a 4096 (fun _ => 0)) := by
  obtain ⟨u,store,out⟩ := Install.run (rsw := rsw) cpu hc image p cov ram (packed.install p h) f
  have pop := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (leaveRun (restorable p h packed out))
  have exec := (store.append (pop.frame (block root 4096 (updated f i a)))).frame
    (block a 4096 (fun _ => 0))
  apply exec.consequence
  · iintro ⟨Hw,Ha,Hr⟩
    iframe Hw Hr Ha
  iintro ⟨⟨Hu,Hr⟩,Ha⟩
  iexists returned s.regs u
  iframe Hu Hr Ha
  ipureintro
  exact ⟨post p h packed out,effect (u := u) p h packed out⟩

theorem valid (h : Input b s t root a d i l n) (f g : Bytes) :
    (contract (GF := GF) cpu b s t root a d i n f g).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract]
  refine Binary.path.bindFrame (post := fun v => Fresh b t v a d l)
    (own := fun v => iprop(v.own cpu ∗ block a 4096 (fun _ => 0)))
    (prepare (rsw := rsw) cpu hc image p cov ram h g) (block root 4096 f) ?_
  intro v fresh
  have part := Binary.path.bindFrame (post := fun w => Packed b t w a d l)
    (own := fun w => w.own cpu) (pointer (rsw := rsw) cpu hc image p cov ram h fresh)
    (iprop% block a 4096 (fun _ => 0) ∗ block root 4096 f)
    (fun _ done => finish cpu hc image p cov ram h done f)
  apply part.consequence _ .rfl
  iintro ⟨⟨Hv,Ha⟩,Hr⟩
  iframe Hv Ha Hr

end M0.Runtime.Kspace.Table.AllocEntry.Success
