import M0.Runtime.Metadata.Borrow.Mapping.Proof
import M0.Runtime.Metadata.Borrow.Grow.Link
import M0.Runtime.Metadata.Borrow.Tree.Layer

/-! A reusable branch rule for an empty slot at any depth. The
continuation runs only after a child was installed and read back. -/
namespace M0.Runtime.Metadata.Borrow.Mapping
open MachCSL LeanRV64D M0.Early M0.Mapped Pools Allocation
open Iris Iris.BI Iris.ProofMode
open Reserve (Level)
open Captured (Live Supply FrameWrites)
set_option maxRecDepth 65536
set_option maxHeartbeats 2100000
variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {s u t : State}
    {i a pa pc exit word : PAddr} {l : Level} {bank : RamBank}
    {tree : Tree.Model} {n : Nat} {goal : Cursors → Goal}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} {cpu : CPU} {real : BootImage}

omit [BootWindow] in
theorem earlierResult {goal : Goal} (first : FrameWrites s.mem u.mem) :
    result (GF := GF) cpu real b exit pc goal u ⊢ result cpu real b exit pc goal s := by
  unfold result
  iintro ⟨%v,%f,%m,%reached,Hv,Htree⟩
  iexists v, f, m
  iframe Hv Htree
  ipureintro
  exact reached.earlier first

theorem grow (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (ram : b.ram.Within machine.ram)
    (target : bank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (h : Grow.Ready b c r s i bank pa)
    (l : Level) (update : Option PAddr → Tree.Model)
    (view : Tree.own (GF := GF) tree ⊢ bytesPointsTo pa 8 (DFrac.own 1) 0 ∗
      (∀ x : Option PAddr, Tree.material pa x -∗ Tree.own (update x)))
    (cont : ∀ a u, Grow.child c = some a → Grow.Advanced b c r i a l u →
      FrameWrites s.mem u.mem →
      path cpu cfg K real b (Descend.exitPC l) u (update (some a))
        (r.takeRange a 4096) (c.step 4096).2 n exit goal) :
    path cpu cfg K real b (Reserve.request l) s tree r c (n+1) exit goal := by
  have step := Grow.valid cpu hc image ram target access p h l real
  unfold Binary.Contract.Valid at step
  dsimp only [Grow.contract] at step
  unfold path
  intro img ok
  have take := Replay.Program.embedTransition step (fun _ m => growRows l m) img ok
  unfold Binary.resumeAt at take ⊢
  unfold resources
  iintro ⟨#Hw,Hc,Hclk,Hp,Hk,⟨Hs,Ht,Hfree⟩,HΦ⟩
  icases view $$ Ht with ⟨Hslot,Hclose⟩
  iapply take
  simp only [Grow.rest,Grow.spare,Tree.material,Tree.slot]
  iframe Hw Hc Hclk Hp Hk Hs Hslot Hfree
  iintro Hc Hclk Hp Hk ⟨%u,%post,Hu,Hmat,Hfree⟩
  ihave Htree := Hclose $$ %(Grow.child c) Hmat
  cases sel : Grow.child c with
  | none =>
    have stop := endpoint_stop (n := n) (exit := exit) h.supply sel
    simp only [Grow.dest,sel,Option.isSome_none,Bool.false_eq_true,ite_false,stop]
    iapply HΦ $$ Hc Hclk Hp Hk
    unfold result resources
    iexists u, r, update none
    iframe Hu Htree Hfree
    ipureintro
    exact ⟨post.writes,.inr ⟨c,l,i,s,h.supply,h.live,sel,rfl,post.stop sel⟩⟩
  | some a =>
    have dest := endpoint_step (n := n) (exit := exit) h.supply sel
    have run := cont a u sel (post.next sel) post.writes
    unfold path at run
    have after := run.consequence .rfl (earlierResult post.writes)
    specialize after img ok
    unfold Binary.resumeAt resources at after
    simp only [Grow.dest,sel,Option.isSome_some,ite_true,dest,advance]
    iapply after
    iframe Hw Hc Hclk Hp Hk Hu Htree Hfree HΦ

end M0.Runtime.Metadata.Borrow.Mapping
