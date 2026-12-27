import M0.Runtime.Init.Processors.Copy
import M0.Runtime.Init.Processors.Capacity
import M0.Runtime.Init.Processors.Coverage

/-! Use the two count return values directly at the caller. With a
single available processor the secondary CPU allocation branch is skipped. -/
namespace M0.Processors
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000


open KernelInit
variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

def countResult (P : Addr → Bool) (cpu : CPU) (ro dt : Bytes) : IProp GF :=
  stopped cpu (sharedMem ro dt) (withReg 3 P KernelInit.Processors.check)

def doneWith (P : Addr → Bool) (cpu : CPU) (ro dt : Bytes) : IProp GF :=
  stopped cpu (Logger.levels ro dt) (withReg 3 P Bsp.check)

def done := doneWith (GF := GF) Reset.primaryGP

omit [CurCtx] in
theorem keeps_gp : keeps 3 KernelInit.Processors.table.flatten = true := by decide +kernel

omit [CurCtx] in
theorem counted (r : RegMap) (xs : Bytes) (h : KernelInit.Processors.check r xs = true) :
    r.get 2 = linked.second ∧ r.get 10 = 1 ∧ (r.get 11).toNat = bootConfig.harts := by
  simp only [KernelInit.Processors.check, Bool.and_eq_true, checkWord_eq, and_assoc] at h
  exact ⟨h.1, h.2.1, bootConfig_supported.count_eq (by decide) h.2.2⟩

variable (P : Addr → Bool)

include hc

theorem first (r : RegMap) (xs ro dt : Bytes) (hs : r.get 2 = linked.second)
    (hp : P (r.get 3) = true) (hi : KernelInit.Processors.inputOK ro dt = true) :
    path (GF := GF) cpu c Logger.retPC (State.own cpu ⟨r,work xs (sharedMem ro dt)⟩)
      allRows Copy.entry (stopped cpu (sharedMem ro dt) (withReg 3 P KernelInit.Processors.ready)) := by
  have ht := KernelInit.Processors.first r xs ro dt
  obtain ⟨hro,hdt⟩ := KernelInit.Processors.project_eq ro dt hi
  rw [KernelInit.Processors.start,set_known r _ _ hs,hro,hdt] at ht
  have hv := observe_live (P := P) (keeps_replay keeps_gp (KernelInit.Processors.indices.take 2530))
    hp ht
  exact path_subset (replay_path KernelInit.Processors.table (KernelInit.Processors.indices.take 2530)
    (observe_path cpu c hc _ _ _ _ _ _ _ hv (frameSound cpu _ _))) covered

open KernelInit.Processors in
theorem second (r : RegMap) (xs ro dt : Bytes)
    (hr : KernelInit.Processors.ready r xs = true) (hp : P (r.get 3) = true)
    (hi : KernelInit.Processors.inputOK ro dt = true) :
    path (GF := GF) cpu c Copy.entry (State.own cpu ⟨r,work xs (sharedMem ro dt)⟩)
      allRows Bsp.startPC (countResult P cpu ro dt) := by
  have h := path_subset ((transfer cpu hc r xs hr).frame (owns (sharedMem ro dt))) copyCovered
  have ht := KernelInit.Processors.last (returned r xs) xs ro dt
  obtain ⟨hro,hdt⟩ := project_eq ro dt hi
  simp only [KernelInit.Processors.ready,Bool.and_eq_true,checkWord_eq,beq_iff_eq,_root_.and_assoc] at hr
  obtain ⟨_,hsp,h8,_,_,_,ha,hb,hd⟩ := hr
  have he : (returned r xs).get 2 = sp := hsp
  have hf : (returned r xs).get 8 = src := h8
  rw [set_known _ _ _ he, set_known _ _ _ hf, prepare, Dram.unchanged _ ha,
    Cpus.project_eq_of_present _ _ _ hb, Collect.sameByte _ hd, hro, hdt] at ht
  have hv := observe_live (P := P) (keeps_replay keeps_gp (KernelInit.Processors.indices.drop 2549))
    (show P ((returned r xs).get 3) = true from hp) ht
  have g := path_subset (replay_path KernelInit.Processors.table
    (KernelInit.Processors.indices.drop 2549) (observe_path cpu c hc _ _ _ _ _ _ _ hv
      (frameSound cpu _ _))) covered
  refine (h.consequence ?_ ?_).reuse g
  · simp only [State.own,work,owns,Span.own]
    iintro ⟨Hr,Hs,Hm⟩
    iframe Hr Hs Hm
  · simp only [State.own,work,owns,Span.own]
    iintro ⟨⟨Hr,Hs⟩,Hm⟩
    iframe Hr Hs Hm

theorem count (r : RegMap) (xs ro dt : Bytes) (hs : r.get 2 = linked.second)
    (hp : P (r.get 3) = true) (hi : KernelInit.Processors.inputOK ro dt = true) :
    path (GF := GF) cpu c Logger.retPC (State.own cpu ⟨r,work xs (sharedMem ro dt)⟩)
      allRows Bsp.startPC (countResult P cpu ro dt) := by
  refine (first cpu hc P r xs ro dt hs hp hi).reuse ?_
  intro img ho
  unfold resumeAt stopped
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨%q,%ys,%hr,H⟩,HΦ⟩
  obtain ⟨ha,hb⟩ := withReg_eq.mp hr
  have h := second cpu hc P q ys ro dt ha hb hi img ho
  unfold resumeAt at h
  iapply h
  iframe Hw Hc Hclk Hp Ht H HΦ

theorem copy (ro dt : Bytes) :
    path (GF := GF) cpu c Bsp.startPC (countResult P cpu ro dt)
      allRows Bsp.retPC (stopped cpu (sharedMem ro dt) (withReg 3 P Bsp.check)) := by
  intro img ho
  unfold resumeAt countResult stopped
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨%r,%xs,%hr,H⟩,HΦ⟩
  obtain ⟨ha,hb⟩ := withReg_eq.mp hr
  obtain ⟨hs,ht,hn⟩ := counted r xs ha
  rw [Bsp.single_hart] at hn
  have hn : r.get 11 = 1 := BitVec.eq_of_toNat_eq hn
  have h := path_subset ((Bsp.execute cpu hc r xs hs ht hn P hb).frame (owns (sharedMem ro dt)))
    bspCovered img ho
  unfold resumeAt stopped at h
  simp only [State.own, work, owns, Span.own] at h
  simp only [State.own, work, owns, Span.own]
  iapply h
  iframe Hw Hc Hclk Hp Ht
  isplitl [H]
  · icases H with ⟨Hr,Hs,Hm⟩
    iframe Hr Hs Hm
  iintro Hc Hclk Hp Ht ⟨⟨%q,%ys,%hq,Hr,Hs,_⟩,Hm⟩
  iapply HΦ $$ Hc Hclk Hp Ht
  iexists q,ys
  iframe Hr Hs Hm
  ipureintro; exact hq

theorem executeWith (ro dt : Bytes) (hi : KernelInit.Processors.inputOK ro dt = true) :
    path (GF := GF) cpu c Logger.retPC (Logger.running P cpu ro dt)
      allRows Bsp.retPC (doneWith P cpu ro dt) := by
  intro img ho
  unfold resumeAt doneWith stopped Logger.running Isa.initialized
  simp only [State.own,work,Logger.levels,owns,Span.own]
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨⟨%r,%xs,%hs,Hr,Hs⟩,Hl,Hmax,Hm⟩,HΦ⟩
  have h := (count cpu hc P r xs ro dt hs.1 hs.2 hi).reuse (copy cpu hc P ro dt) img ho
  unfold resumeAt stopped at h
  simp only [State.own,work,owns,Span.own] at h
  iapply h
  iframe Hw Hc Hclk Hp Ht Hr Hs Hm
  iintro Hc Hclk Hp Ht ⟨%q,%ys,%hq,Hr,Hs,Hm⟩
  iapply HΦ $$ Hc Hclk Hp Ht
  iexists q,ys
  iframe Hr Hs Hl Hmax Hm
  ipureintro; exact hq

end M0.Processors
