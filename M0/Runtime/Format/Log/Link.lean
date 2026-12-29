import M0.Runtime.Format.Log.Proof
import M0.Runtime.FrameAllocator.Stack
import M0.Runtime.FrameAllocator.Release.Spec

/-! Use one stack exchange for both calls to the logger. Restore
the memory span order before handing ownership back to the logger. -/
namespace M0.Runtime.Format.Console.Log
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 300000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {vec : PAddr} {F K : IProp GF} {img : Image}
    {r u : RegMap} {xs ys : Bytes} {m : Memory} {d : LogSite} {base limit w v : PAddr}

open FrameAllocator

def location : WriteLog.Place → LogFrame
  | .allocator => .allocator
  | .kspace => .kspace

omit [Board] [BootWindow] [MachGS hlc GF] [CurCtx] in
theorem header {head : Span} {s : State} {site : WriteLog.Place}
    (hi : initStackPA.toNat + initStackSize < head.base.toNat)
    (logged : WriteLog.Post s ⟨r,head :: stackArea xs :: m⟩ base limit site) :
    Header (location site) r xs (head :: m) := by
  have shift {a n v} (old : Report.Word (head :: stackArea xs :: m) a n v) :
      Report.Word (Node.Cpus.memory xs (head :: m)) a n v := (FrameAllocator.stackWord hi).mp old
  have a := logged.args
  have e := logged.enter
  cases site <;> exact ⟨e.ra,e.sp,e.out,e.vtable,e.fmt,e.args,
    ⟨⟨shift a.level,shift a.first,shift a.levelFmt⟩,shift a.present,shift a.empty,shift a.payload,
      shift a.second,shift a.nameFmt,shift a.third,shift a.dataFmt⟩⟩

omit [Board] [BootWindow] [MachGS hlc GF] [CurCtx] in
theorem args {head : Span} {s : State}
    (hi : initStackPA.toNat + initStackSize < head.base.toNat)
    (logged : WriteLog.Post s ⟨r,head :: stackArea xs :: m⟩ base limit) :
    Args .allocator base limit r xs (head :: m) := by
  have shift {a n v} (old : Report.Word (head :: stackArea xs :: m) a n v) :
      Report.Word (Node.Cpus.memory xs (head :: m)) a n v := (FrameAllocator.stackWord hi).mp old
  have f := logged.fields
  refine ⟨header hi logged,
    ⟨?_,?_⟩,⟨shift f.value,shift f.display⟩,shift f.lo,shift f.hi⟩
  · exact (Allocation.head_word (s := stackArea xs) (a := physical (Take.stack+0x190))
      (n := 8) (by change (stackArea (fun _ => 0)).covers _ _ = true; decide +kernel)).mp (shift f.format)
  · rw [show payloadOff LogSite.allocator.frame + 8 = (physical (Take.stack+0x198)).toNat - initStackPA.toNat by decide +kernel]
    exact (Allocation.head_word (s := stackArea xs) (a := physical (Take.stack+0x198))
      (n := 8) (by change (stackArea (fun _ => 0)).covers _ _ = true; decide +kernel)).mp (shift f.args)

structure Back (s t : State) (site : WriteLog.Place := .allocator) : Prop extends Release.Returned s t site where
  s10 : t.regs.get 26 = s.regs.get 26
  s11 : t.regs.get 27 = s.regs.get 27

omit [Board] [BootWindow] [MachGS hlc GF] [CurCtx] in
private theorem backOf {head : Span} {site : WriteLog.Place}
    (hi : initStackPA.toNat + initStackSize < head.base.toNat)
    (post : Done (location site) r xs u ys) :
    Back ⟨r,head :: stackArea xs :: m⟩ ⟨u,head :: stackArea ys :: m⟩ site := by
  cases site <;> exact ⟨⟨post.toReturned,post.gp,stackWrites (by decide +kernel) hi post.above⟩,
    post.s10,post.s11⟩

omit [BootWindow] in
theorem framed {s t : State} {site : WriteLog.Place}
    (logged : WriteLog.Post s t base limit site) (stack : Framed t.mem) (ro : ReadOnly img t.mem)
    (execute : ∀ {r : RegMap} {head : Span} {xs : Bytes} {m : Memory},
      initStackPA.toNat + initStackSize < head.base.toNat →
      WriteLog.Post s ⟨r,head :: stackArea xs :: m⟩ base limit site →
      ReadOnly img (Node.Cpus.memory xs (head :: m)) →
      windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu KA.fmtWrite ∗ K ∗
        (frame r xs (head :: m)).own cpu ∗ Sbi.trap cpu vec ∗ F ∗
        Binary.resumeAt K cpu c loggedPC
          iprop(∃ q ys, ⌜Done (location site) r xs q ys⌝ ∗
            (frame q ys (head :: m)).own cpu ∗ Sbi.trap cpu vec ∗ F)
        ⊢ wpLoop cpu) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu KA.fmtWrite ∗ K ∗
      t.own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt K cpu c loggedPC
        iprop(∃ u : State, ⌜Back t u site⌝ ∗ u.own cpu ∗ Sbi.trap cpu vec ∗ F)
      ⊢ wpLoop cpu := by
  obtain ⟨r,m⟩ := t
  obtain ⟨head,xs,rest,eq,hi⟩ := stack
  change m = _ at eq
  subst m
  have readOnly : ReadOnly img (Node.Cpus.memory xs (head :: rest)) :=
    fun hit => (FrameAllocator.stackWord hi).mp (ro hit)
  have call := execute (r := r) (head := head) (xs := xs) (m := rest) hi logged readOnly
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
    exact backOf hi post
  iframe Htrap HF
  iapply FrameAllocator.exchange cpu q (stackArea ys) head rest
  iexact Hout

theorem allocator {s t : State} (h : Session cpu c K vec F img)
    (logged : WriteLog.Post s t base limit) (stack : Framed t.mem)
    (text : Literals img .allocator) (dots : Dots img) (ro : ReadOnly img t.mem) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu KA.fmtWrite ∗ K ∗
      t.own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt K cpu c loggedPC
        iprop(∃ u : State, ⌜Back t u⌝ ∗ u.own cpu ∗ Sbi.trap cpu vec ∗ F)
      ⊢ wpLoop cpu := by
  refine framed (cpu := cpu) (c := c) (K := K) (vec := vec) (F := F) logged stack ro ?_
  intro r head xs m hi log mem
  have call := valid h (args (r := r) (head := head) (xs := xs) (m := m) hi log) text dots mem
  dsimp only [location,LogSite.frame] at call ⊢
  exact call

end M0.Runtime.Format.Console.Log
