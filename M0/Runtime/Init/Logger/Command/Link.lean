import M0.Runtime.Init.Logger.Command.Proof

/-! Link the callback and atomic retry loop to the cache miss in
ostd::init. The scratch writes are confined to the caller's stack. -/
namespace M0.Logger.Command
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early M0.Rust.PostFdt

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

def rows := code prepare ++ (exchangeRows ++ (code argSites ++ (parseRows ++ code releaseSites)))

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def memory (xs vs : Bytes) : IProp GF := iprop%
  block KernelInit.floor scratchSize xs ∗ block pa 4 cached ∗ owns (argsMem vs)

theorem run (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs vs : Bytes) (hs : r.get 2 = KernelInit.linked.second) :
    ∃ (q : RegMap) (out : Bytes), q.get 2 = KernelInit.linked.second ∧ q.get 3 = r.get 3 ∧
    path (GF := GF) cpu c start
      iprop(gprFile cpu r ∗ block KernelInit.floor scratchSize xs ∗ status pa 0 ∗ owns (argsMem vs))
      rows setupPC iprop(gprFile cpu (q.set 10 8) ∗ memory out vs) := by
  obtain ⟨u,ys,hg,ok⟩ := guard r xs hs
  simp only [enterOK,Bool.and_eq_true,checkWord_eq,and_assoc] at ok
  obtain ⟨sp,h8,hp,hm,ho,hra⟩ := ok
  obtain ⟨v,hl,h9⟩ := load (ex.regs u 0 0) vs
  have sv : v.get 2 = Command.sp :=
    (run_preserves (k := 2) (by decide +kernel) hl).trans sp
  have pv : v.get 8 = KA.cmdOnce :=
    (run_preserves (k := 8) (by decide +kernel) hl).trans h8
  obtain ⟨q,out,cmd,hr,hq⟩ := release v ys vs sv pv ((checkWord_eq _ _).mp h9) hra
  simp only [exitOK,Bool.and_eq_true,checkWord_eq,List.all_eq_true,List.mem_range,beq_iff_eq,and_assoc] at hq
  have bytes : block (GF := GF) pa 4 cmd ⊢ block pa 4 cached := block_congr hq.2.2
  have gp : u.get 3 = r.get 3 := run_preserves (k := 3) (by decide +kernel) hg
  have gp' : v.get 3 = u.get 3 := run_preserves (k := 3) (by decide +kernel) hl
  have gp'' : q.get 3 = v.get 3 := run_preserves (k := 3) (by decide +kernel) hr
  refine ⟨q,out,hq.1,gp''.trans (gp'.trans gp),?_⟩
  have h1 := run_path cpu c hc _ _ _ _ _ hg
  have h2 := acquire cpu hc u hp hm ho
  have h3 := run_path cpu c hc _ _ _ _ _ hl
  have h4 := parse cpu hc v
  have h5 := run_path cpu c hc _ _ _ _ _ hr
  rw [set_known q 10 _ hq.2.1]
  let stack := block (GF := GF) KernelInit.floor scratchSize ys
  simp only [State.own, before, scratch, cache, owns, Span.own,
    show block (GF := GF) pa 4 (Publish.bytes 0) = status pa 0 from rfl,
    show block (GF := GF) pa 4 (Publish.bytes 1) = status pa 1 from rfl] at h1 h5
  unfold State.own at h3
  refine ((h1.frame (owns (argsMem vs))).consequence ?_ .rfl).append ?_
  · iintro ⟨Hr,Hs,Hc,Hv⟩
    iframe Hr Hs Hc Hv
  refine ((h2.frame iprop(stack ∗ owns (argsMem vs))).consequence ?_ .rfl).append ?_
  · iintro ⟨⟨Hr,Hs,Hc,_⟩,Hv⟩
    iframe Hr Hs Hc Hv
  refine ((h3.frame iprop(stack ∗ status pa 1)).consequence ?_ .rfl).append ?_
  · iintro ⟨⟨Hr,Hc⟩,Hs,Hv⟩
    iframe Hr Hs Hc Hv
  refine ((h4.frame iprop(stack ∗ status pa 1 ∗ owns (argsMem vs))).consequence ?_ .rfl).append ?_
  · iintro ⟨⟨Hr,Hv⟩,Hs,Hc⟩
    iframe Hr Hs Hc Hv
  refine h5.consequence .rfl ?_
  unfold memory
  iintro ⟨Hr,Hs,Hc,Hv⟩
  iframe Hr Hs Hv
  iapply bytes $$ Hc

end M0.Logger.Command
