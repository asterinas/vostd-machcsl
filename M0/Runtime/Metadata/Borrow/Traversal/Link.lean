import M0.Runtime.Metadata.Borrow.Traversal.Proof

/-! The same windows of dfs_walk_on_leave are available at each
invocation. Keep the identity leaf and all six gaps separate from the
mapped translation words. No parser or launch trace enters this proof. -/
namespace M0.Runtime.Metadata.Borrow.Traversal
open MachCSL LeanRV64D M0.Early M0.Mapped
open Allocation (imageBank)
open FrameMeta (metaSP)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 6500000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {s r : State}

omit [BootWindow] in
private theorem withinRows {cpu : CPU} {pc pf : PAddr} {P Q : IProp GF} {xs : Switch.Code}
    (h : path cpu cfg pc P xs pf Q)
    (sub : ∀ x ∈ xs, x ∈ rows := by
      intro a ha
      simp only [rows,List.mem_append] at ha ⊢
      grind only) :
    path cpu cfg pc P rows pf Q := Replay.Program.embed h sub

/-- Follow the two high pointers, scan the level-two table, return
to the second frame and prepare the first PTE conversion. -/
theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (root : Root.Post r s)
    (ptr : s.regs.get 2 = metaSP + (-224)) (space : Walk.StackSpace s.mem) :
    path (GF := GF) cpu cfg Root.dfsPC iprop(s.own cpu ∗ tables) rows Update.fromReprPC
      iprop(∃ t : State, ⌜Post s t⌝ ∗ t.own cpu ∗ tables) := by
  intro img ok
  have start := prologue cpu hc bank (Walk.readyAt space ptr (by rw [root.level]; decide)) img ok
  unfold tables ranges
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,⟨Hs,Hpte,Hr,Hgap,Hchild,Hfirst,Htail,Hlast⟩,HΦ⟩
  iapply start
  iframe Hw Hc Hclk Hp HT Hs
  unfold resumeAt
  iintro Hc Hclk Hp HT ⟨%z,%walk,Hz⟩
  have step := withinRows (Skip.fromWalk cpu hc bank root walk) |> (· img ok)
  have scan := Skip.toLinear cpu hc bank root walk
  have leaf := Skip.throughLinear cpu hc bank root walk
  have loop := withinRows (scan.reuse (leaf.frame _)) |> (· img ok)
  have rest := withinRows (Skip.toHigh cpu hc bank root walk) |> (· img ok)
  have dive := withinRows (Dive.fromWalk cpu hc bank root walk) |> (· img ok)
  unfold resumeAt at step loop rest dive
  iapply step
  iframe Hw Hc Hclk Hp HT Hz Hpte
  iintro Hc Hclk Hp HT ⟨Hz,Hpte⟩
  iapply loop
  iframe Hw Hc Hclk Hp HT Hz Hr
  iintro Hc Hclk Hp HT ⟨Hz,Hr⟩
  iapply rest
  iframe Hw Hc Hclk Hp HT Hz Hgap
  iintro Hc Hclk Hp HT ⟨Hz,Hgap⟩
  iapply dive
  iframe Hw Hc Hclk Hp HT Hz
  iintro Hc Hclk Hp HT ⟨%u,%call,Hu⟩
  have child := prologue cpu hc bank (Walk.childReady ptr space walk call) img ok
  unfold resumeAt at child
  iapply child
  iframe Hw Hc Hclk Hp HT Hu
  iintro Hc Hclk Hp HT ⟨%v,%parent,Hv⟩
  have walkChild := withinRows (Walk.scanChild cpu hc bank call parent) |> (· img ok)
  have recurse := withinRows (Dive.fromChild cpu hc bank call parent) |> (· img ok)
  unfold resumeAt at walkChild recurse
  iapply walkChild
  iframe Hw Hc Hclk Hp HT Hv Hchild
  iintro Hc Hclk Hp HT ⟨Hv,Hchild⟩
  iapply recurse
  iframe Hw Hc Hclk Hp HT Hv
  iintro Hc Hclk Hp HT ⟨%y,%second,Hy⟩
  obtain ⟨childSP,childStack⟩ := Walk.descentStack ptr space walk call
  obtain ⟨sp,saved⟩ := Walk.descentStack childSP childStack parent second
  have ready := Walk.readyAt saved sp (by rw [second.level]; decide)
  have push := prologue cpu hc bank ready img ok
  unfold resumeAt at push
  iapply push
  iframe Hw Hc Hclk Hp HT Hy
  iintro Hc Hclk Hp HT ⟨%w,%frame,Hw2⟩
  have lower := withinRows (Walk.scanSecond cpu hc bank second frame) |> (· img ok)
  have pop := withinRows (lastAndReturn cpu hc bank second saved ready frame) |> (· img ok)
  unfold resumeAt at lower pop
  iapply lower
  iframe Hw Hc Hclk Hp HT Hw2 Hfirst Htail
  iintro Hc Hclk Hp HT ⟨Hw2,Hfirst,Htail⟩
  iapply pop
  iframe Hw Hc Hclk Hp HT Hw2 Hlast
  iintro Hc Hclk Hp HT ⟨⟨%out,%done,Hout⟩,Hlast⟩
  have base : Walk.StackSpace out.mem := returned second frame saved done
  have update := withinRows (Update.fromFinish cpu hc bank base (done.stack.trans sp)) |> (· img ok)
  unfold resumeAt at update
  iapply update
  iframe Hw Hc Hclk Hp HT Hout
  iintro Hc Hclk Hp HT ⟨%t,%post,Ht⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists t
  iframe Ht Hpte Hr Hgap Hchild Hfirst Htail Hlast
  ipureintro
  exact ⟨Update.packed call parent second done post,fun h => post.writes.has (base h),
    post.stack.trans (done.stack.trans sp),z,u,v,y,w,out,walk,call,parent,second,frame,done,post⟩

end M0.Runtime.Metadata.Borrow.Traversal
