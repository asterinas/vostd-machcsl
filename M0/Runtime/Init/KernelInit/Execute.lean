import M0.Runtime.Init.KernelInit.Live
import M0.Runtime.Init.KernelInit.Coverage

/-! Stack ownership passes from the three call frames to Fdt::cpus and
then to the ISA parser. The two additional BSS reads are framed back out. -/
namespace M0.KernelInit
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

open Regions M0.Rust.PostFdt

def isaPA := KA.highPA KA.isaExtensions

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def flags : IProp GF := iprop%
  block Isa.logPA 1 (fun _ => 0) ∗ block Isa.flagPA 4 (fun _ => 0)

def afterFlags : IProp GF := iprop%
  Bss.zeroRange Bss.startPA Isa.logPA ∗ Bss.zeroRange (Isa.logPA + 1) globalPA ∗
  Bss.zeroRange (oncePA + 4) isaPA ∗ Bss.zeroRange isaPA Isa.flagPA ∗
  Bss.zeroRange (Isa.flagPA + 4) (KA.highPA KA.earlyInfo) ∗ Bss.zeroRange (earlyPA + 4) Bss.endPA

theorem extract_flags : Bss.afterInfo ⊢@{IProp GF} flags ∗ afterFlags := by
  unfold Bss.afterInfo afterFlags flags
  have h1 := Bss.zero_split (GF := GF) Bss.startPA Isa.logPA globalPA
  have h2 := Bss.zero_split (GF := GF) Isa.logPA (Isa.logPA + 1) globalPA
  have h3 := Bss.zero_split (GF := GF) (oncePA + 4) isaPA (KA.highPA KA.earlyInfo)
  have h4 := Bss.zero_split (GF := GF) isaPA Isa.flagPA (KA.highPA KA.earlyInfo)
  have h5 := Bss.zero_split (GF := GF) Isa.flagPA (Isa.flagPA + 4) (KA.highPA KA.earlyInfo)
  have eq1 : Bss.zeroRange (GF := GF) Isa.logPA (Isa.logPA + 1) =
      block Isa.logPA 1 (fun _ => 0) := by
    unfold Bss.zeroRange
    rw [show (Isa.logPA + 1).toNat - Isa.logPA.toNat = 1 by decide +kernel]
  have eq2 : Bss.zeroRange (GF := GF) Isa.flagPA (Isa.flagPA + 4) =
      block Isa.flagPA 4 (fun _ => 0) := by
    unfold Bss.zeroRange
    rw [show (Isa.flagPA + 4).toNat - Isa.flagPA.toNat = 4 by decide +kernel]
  rw [eq1] at h2
  rw [eq2] at h5
  iintro ⟨Ha,Hb,Hc⟩
  icases h1 $$ Ha with ⟨H1,Ha⟩
  icases h2 $$ Ha with ⟨Hl,H2⟩
  icases h3 $$ Hb with ⟨H3,Hb⟩
  icases h4 $$ Hb with ⟨H4,Hb⟩
  icases h5 $$ Hb with ⟨Hf,H5⟩
  iframe Hl Hf H1 H2 H3 H4 H5 Hc

omit [CurCtx] in
theorem cpus_keep : keeps 3 Cpus.table.flatten = true := by decide +kernel

omit [CurCtx] in
theorem isa_keep : keeps 3 Isa.table.flatten = true := by decide +kernel

theorem cpus (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs ro dt : Bytes) (hr : r.get 2 = frameSP)
    (hs : checkWord (read xs 0x30c8 8) Cpus.savedPC = true)
    (hi : Cpus.inputOK ro dt = true) (P : Addr → Bool) (hp : P (r.get 3) = true) :
    path (GF := GF) cpu c prologueEnd (State.own cpu ⟨r, work xs (sharedMem ro dt)⟩)
      allRows Cpus.donePC (stopped cpu (sharedMem ro dt) (withReg 3 P Cpus.check)) := by
  have ht := Cpus.certificate r xs ro dt
  rw [Cpus.start,set_known r _ _ hr,Cpus.linkedSP,Dram.unchanged _ ((checkWord_eq _ _).mp hs),
    (Cpus.project_eq _ _ hi).1,(Cpus.project_eq _ _ hi).2] at ht
  exact path_subset (replay_path Cpus.table Cpus.indices (observe_path cpu c hc _ _ _ _ _ _ _
    (observe_live (P := P) (keeps_replay cpus_keep Cpus.indices) hp ht) (frameSound cpu _ _))) cpuCoverage

theorem insert (cpu : CPU) (r : RegMap) (xs ro dt : Bytes) :
    State.own cpu ⟨r, work xs (sharedMem ro dt)⟩ ∗ flags ⊢@{IProp GF}
      State.own cpu ⟨r, work xs (Isa.shared ro dt)⟩ := by
  simp only [State.own,work,Isa.shared,owns,Span.own,flags]
  iintro ⟨⟨Hr,Hs,Hm⟩,Hl,Hf⟩
  iframe Hr Hs Hl Hf Hm

theorem parse (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (ro dt : Bytes) (hi : Isa.inputOK ro dt = true) (P : Addr → Bool) :
    path (GF := GF) cpu c Cpus.donePC iprop(stopped cpu (sharedMem ro dt) (withReg 3 P Cpus.check) ∗ flags)
      allRows Isa.acquirePC (stopped cpu (Isa.shared ro dt) (withReg 3 P Isa.check)) := by
  intro img ho
  unfold resumeAt stopped
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨⟨%r,%xs,%hr,H⟩,Hf⟩,HΦ⟩
  obtain ⟨hr,hp⟩ := withReg_eq.mp hr
  have ht := Isa.certificate r xs ro dt
  rw [Isa.start_eq _ _ _ _ hr hi,(Isa.project_eq _ _ hi).1,(Isa.project_eq _ _ hi).2] at ht
  have hv := observe_live (P := P) (keeps_replay isa_keep Isa.indices) hp ht
  have he := ((path_subset (replay_path Isa.table Isa.indices
    (observe_path cpu c hc _ _ _ _ _ _ _ hv (frameSound cpu _ _))) covered).consequence
      (insert cpu r xs ro dt) .rfl) img ho
  unfold resumeAt stopped at he
  iapply he
  iframe Hw Hc Hclk Hp Ht H Hf HΦ

def done (P : Addr → Bool) (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  stopped cpu (Isa.shared ro dt) (withReg 3 P Isa.check) ∗ ∃ (r : RegMap) (w u : Nat → Addr), retained r w u

theorem execute (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (hs : r.get 2 = Rust.stackVA) (vs up : Bytes) (w u : Nat → Addr)
    (ro dt : Bytes) (hi : Cpus.inputOK ro dt = true) (hj : Isa.inputOK ro dt = true)
    (P : Addr → Bool) (hp : P (r.get 3) = true) :
    path (GF := GF) cpu c Publish.caller
      iprop((gprFile cpu r ∗ available vs up w u) ∗ owns (sharedMem ro dt) ∗ flags)
      allRows Isa.acquirePC (done P cpu ro dt) := by
  have first := path_subset (prepared cpu hc r hs vs up w u) callCoverage
  have second := cpus cpu hc (thirdRegs linked r) (savedStack r vs up w) ro dt rfl
    (Cpus.savedPC_eq ..) hi P hp
  have third := parse cpu hc ro dt hj P
  let fr := iprop(owns (GF := GF) (sharedMem ro dt) ∗ flags)
  refine ((first.frame fr).reuse (((second.frame _).reuse third).frame
    (retained r w u) |>.consequence ?_ ?_))
  · simp only [State.own,work,owns,Span.own,fr]
    iintro ⟨⟨Hr,Hs,Hrsv⟩,Hm,Hf⟩
    iframe Hr Hs Hm Hf Hrsv
  · unfold done
    iintro ⟨H,Hr⟩
    iframe H
    iexists r,w,u
    iexact Hr

end M0.KernelInit
