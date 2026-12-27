import M0.Runtime.Init.KernelInit.Release
import M0.Runtime.Init.KernelInit.Boot

/-! Return to ostd::init with the global extension bits and completion
word. The loop permits any number of unsuccessful SC attempts. -/
namespace M0.KernelInit.Isa
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

open M0.Rust.PostFdt

def onceRows := exchangeRows ++ releaseRows

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem initializeOnce (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs : Bytes) (h : check r xs = true) :
    path (GF := GF) cpu c acquirePC
      iprop((gprFile cpu r ∗ status flagPA 0) ∗ block floor 0x30d0 xs ∗
        block isaPA 16 (fun _ => 0))
      onceRows Cpus.savedPC (returned (r.get 3) cpu xs) := by
  have hr := h
  simp only [check, Bool.and_eq_true, checkWord_eq, and_assoc] at hr
  obtain ⟨_,_,_,_,hp,hm,ho,_⟩ := hr
  refine ((acquire cpu hc r hp hm ho).frame _).append
    ((release cpu hc r xs h).consequence ?_ .rfl)
  iintro ⟨⟨Hr,Hf⟩,Hs,Hd⟩
  iframe Hr Hs Hd Hf

def restBss : IProp GF := iprop%
  Bss.zeroRange Bss.startPA logPA ∗ Bss.zeroRange (logPA + 1) globalPA ∗
  Bss.zeroRange (oncePA + 4) isaPA ∗
  Bss.zeroRange (flagPA + 4) (KA.highPA KA.earlyInfo) ∗ Bss.zeroRange (earlyPA + 4) Bss.endPA

def initialized (P : Addr → Bool) (cpu : CPU) : IProp GF := iprop%
  ∃ (r : RegMap) (xs : Bytes), ⌜r.get 2 = linked.second ∧ P (r.get 3) = true⌝ ∗
    gprFile cpu r ∗ block floor 0x30d0 xs

def globals : IProp GF := iprop%
  block isaPA 16 dataBytes ∗ status flagPA 2 ∗
  block logPA 1 (fun _ => 0) ∗ restBss

def preserved (ro dt : Bytes) : IProp GF := iprop%
  globals ∗ owns (sharedMem ro dt) ∗ ∃ (q : RegMap) (w u : Nat → Addr), retained q w u

theorem fromParser (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (ro dt : Bytes) (P : Addr → Bool) :
    path (GF := GF) cpu c acquirePC iprop(KernelInit.done P cpu ro dt ∗ afterFlags)
      onceRows Cpus.savedPC iprop(initialized P cpu ∗ preserved ro dt) := by
  intro img ho
  have hz : block (GF := GF) flagPA 4 (fun _ => 0) ⊢ status flagPA 0 := Early.zero_word _ _
  have hd : Bss.zeroRange (GF := GF) isaPA flagPA = block isaPA 16 (fun _ => 0) := by
    rw [Bss.zeroRange, show flagPA.toNat - isaPA.toNat = 16 by decide +kernel]
  unfold resumeAt KernelInit.done stopped afterFlags
  rw [hd]
  simp only [State.own, work, shared, owns, Span.own]
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨⟨H,Hret⟩,Ha,Hb,Hd,Hdata,He,Hg⟩,HΦ⟩
  icases H with ⟨%r,%xs,%hr,Hr,Hxs,Hlog,Hflag,Hm⟩
  obtain ⟨hr,hp⟩ := withReg_eq.mp hr
  have he := initializeOnce cpu hc r xs hr img ho
  unfold resumeAt returned at he
  iapply he
  iframe Hw Hc Hclk Hp Ht Hr Hxs Hdata
  isplitl [Hflag]
  · iapply hz $$ Hflag
  iintro Hc Hclk Hp Ht ⟨%q,%hs,Hr,Hxs,Hdata,Hflag⟩
  iapply HΦ $$ Hc Hclk Hp Ht
  unfold initialized preserved globals restBss
  iframe Hdata Hflag Hlog Ha Hb Hd He Hg Hm Hret
  iexists q,xs
  iframe Hr Hxs
  ipureintro
  exact ⟨hs.1, hs.2.symm ▸ hp⟩

end M0.KernelInit.Isa
