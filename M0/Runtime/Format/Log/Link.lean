import M0.Runtime.Format.Log.Proof
import M0.Runtime.FrameAllocator.Stack
import M0.Runtime.FrameAllocator.Release.Spec

/-! Apply the shared formatter contract at the allocator call. Restore
the memory span order before handing ownership back to the logger. -/
namespace M0.Runtime.Format.Console.Log
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {vec : PAddr} {F K : IProp GF} {img : Image}
    {r u : RegMap} {xs ys : Bytes} {m : Memory} {d : LogSite} {base limit w v : PAddr}

open FrameAllocator

omit [Board] [BootWindow] [MachGS hlc GF] [CurCtx] in
theorem args {head : Span} {s : State}
    (hi : initStackPA.toNat + initStackSize < head.base.toNat)
    (logged : WriteLog.Post s ⟨r,head :: stackArea xs :: m⟩ base limit) :
    Args .allocator base limit r xs (head :: m) := by
  have shift {a n v} (old : Report.Word (head :: stackArea xs :: m) a n v) :
      Report.Word (Node.Cpus.memory xs (head :: m)) a n v := (FrameAllocator.stackWord hi).mp old
  have a := logged.args
  have f := logged.fields
  have e := logged.enter
  refine ⟨e.ra,e.sp,e.out,e.vtable,e.fmt,e.args,
    ⟨⟨shift a.level,shift a.first,shift a.levelFmt⟩,shift a.present,shift a.empty,shift a.payload,
      shift a.second,shift a.nameFmt,shift a.third,shift a.dataFmt⟩,
    ⟨?_,?_⟩,⟨shift f.value,shift f.display⟩,shift f.lo,shift f.hi⟩
  · exact (Allocation.head_word (s := stackArea xs) (a := physical (Take.stack+0x190))
      (n := 8) (by change (stackArea (fun _ => 0)).covers _ _ = true; decide +kernel)).mp (shift f.format)
  · rw [show payloadOff .allocator + 8 = (physical (Take.stack+0x198)).toNat - initStackPA.toNat by decide +kernel]
    exact (Allocation.head_word (s := stackArea xs) (a := physical (Take.stack+0x198))
      (n := 8) (by change (stackArea (fun _ => 0)).covers _ _ = true; decide +kernel)).mp (shift f.args)

structure Back (s t : State) : Prop extends Release.Returned s t where
  s10 : t.regs.get 26 = s.regs.get 26
  s11 : t.regs.get 27 = s.regs.get 27

theorem allocator {s t : State} (h : Session cpu c K vec F img)
    (logged : WriteLog.Post s t base limit) (stack : Framed t.mem)
    (text : Literals img .allocator) (dots : Dots img) (ro : ReadOnly img t.mem) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu KA.fmtWrite ∗ K ∗
      t.own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt K cpu c loggedPC
        iprop(∃ u : State, ⌜Back t u⌝ ∗ u.own cpu ∗ Sbi.trap cpu vec ∗ F)
      ⊢ wpLoop cpu := by
  obtain ⟨r,m⟩ := t
  obtain ⟨head,xs,rest,eq,hi⟩ := stack
  change m = _ at eq
  subst m
  have readOnly : ReadOnly img (Node.Cpus.memory xs (head :: rest)) :=
    fun hit => (FrameAllocator.stackWord hi).mp (ro hit)
  have call := valid h (args hi logged) text dots readOnly
  have eq (u : RegMap) (stack : Bytes) : frame u stack (head :: rest) =
      State.mk u (stackArea stack :: head :: rest) := rfl
  simp only [eq] at call
  unfold Binary.resumeAt at call ⊢
  iintro ⟨Hw,Hc,Hclk,Hp,HT,Hs,Htrap,HF,HΦ⟩
  icases FrameAllocator.exchange cpu r head (stackArea xs) rest $$ Hs with Hview
  iapply call
  iframe Hw Hc Hclk Hp HT Htrap HF
  isplitl [Hview]
  · iexact Hview
  iintro Hc Hclk Hp HT ⟨%q,%ys,%post,Hout,Htrap,HF⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists State.mk q (head :: stackArea ys :: rest)
  isplit
  · ipureintro
    exact ⟨⟨post.toReturned,post.gp,stackWrites (by decide +kernel) hi post.above⟩,
      post.s10,post.s11⟩
  iframe Htrap HF
  iapply FrameAllocator.exchange cpu q (stackArea ys) head rest
  iexact Hout

end M0.Runtime.Format.Console.Log
