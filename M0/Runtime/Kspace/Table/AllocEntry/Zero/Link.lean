import M0.Runtime.Kspace.Table.AllocEntry.Zero.Proof
import M0.Runtime.Kspace.Table.Lock.Field
import MachCSL.Binary.Bind

/-! The first 4 KiB of the newly acquired page are cleared through
the direct map. No assumptions are needed about the two padding bytes
in the descriptor's lock word. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Zero
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} {b : BootConfig}
    {s t u : State} {d : Nat} {a sp : PAddr} {l : BitVec 8} {x : BitVec 32}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc image p cov ram

theorem acquire (h : Input b s a sp x) (out : Memset.Post (filling s a) u) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg clearReturn
      (u.own cpu) lockRows lockReturn (t.own cpu) ∧ Post b s t a x := by
  have start := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (lockRun out h.frame.aligned)
  have ptr : (locking u a).regs.get 10 = Slot.va a 0 := (BitVec.add_zero _).symm
  have word : Report.Word (locking u a).mem (Table.Claim.flag b a) 4 x := by
    change Report.Word u.mem _ _ _
    rw [out.mem]
    exact h.word
  obtain ⟨t,body,held⟩ := Table.Lock.runSlot (rsw := rsw) cpu hc image p cov ram h.frame ptr
    word h.free
  have ra : jumpPc ((locking u a).regs.get 1) = lockReturn := by
    change jumpPc lockReturn = lockReturn
    decide +kernel
  rw [ra] at body
  exact ⟨t,start.append body,post h out held⟩

theorem valid (h : Input b s a sp x) (f : Bytes) :
    (contract (GF := GF) cpu b s a x f).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  have access := Tree.access cpu hc b rsw
  have first := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (fillRun h.ready.toArgs h.ready.aligned)
  have zero := Memset.valid cpu hc ram access h.ready.region (fillArgs s a) (by decide +kernel) f
  unfold Binary.Contract.Valid at zero ⊢
  dsimp only [contract,Memset.contract] at zero ⊢
  refine Binary.path.bind (post := Memset.Post (filling s a))
    (own := fun u => iprop(u.own cpu ∗ block a 4096 (fun _ => 0)))
    ((first.frame (block a 4096 f)).append zero) ?_
  intro u out
  obtain ⟨t,body,held⟩ := acquire (rsw := rsw) cpu hc image p cov ram h out
  apply (body.frame (block a 4096 (fun _ => 0))).consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact held

theorem fromClaim (frame : Slot.Frame b a) (region : Memset.Region b.ram a 4096)
    (claimed : Claimed.Post b s t a d l) (f : Bytes) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg claimReturn
      iprop(t.own cpu ∗ block a 4096 f) rows lockReturn
      (iprop% ∃ u : State, ⌜∃ x, Post b t u a x ∧ x &&& 255 = 0⌝ ∗
        u.own cpu ∗ block a 4096 (fun _ => 0)) := by
  intro code ok
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨⟨Hr,Hm⟩,Hpage⟩,HΦ⟩
  ihave %init := Table.Lock.unlocked (hlc := hlc) (GF := GF) claimed.flags claimed.lock $$ Hm
  obtain ⟨x,word,free⟩ := init
  have h : Input b t a (Stack.addr d) x :=
    ⟨⟨claimed.clear,region,frame.aligned⟩,frame,word,free⟩
  have run := valid (rsw := rsw) cpu hc image p cov ram h f code ok
  dsimp only [contract,Binary.resumeAt,State.own] at run
  iapply run
  iframe Hw Hc Hclk Hp HT Hr Hm Hpage
  iintro Hc Hclk Hp HT ⟨%u,%held,Ht,Hpage⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists u
  iframe Ht Hpage
  ipureintro
  exact ⟨x,held,free⟩

end M0.Runtime.Kspace.Table.AllocEntry.Zero
