import M0.Runtime.Init.Logger.Execute
import M0.Memory.Allocator

/-! Relate the state and maximum-level slots to the cleared bytes of
BSS. The data object is taken separately from the loaded image. -/
namespace M0.Logger
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384


open M0.Rust.PostFdt KernelInit

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

abbrev maxGaps := Bss.Gaps.remove maxPA 8 Allocator.allocatorGaps
abbrev stateGaps := Bss.Gaps.remove statePA 8 maxGaps
abbrev cmdGaps := Bss.Gaps.remove Command.pa 4 stateGaps
abbrev logGaps := Bss.Gaps.remove customPA 1 cmdGaps

/-- The max level, logger state, command-line cell and custom dispatch
byte may be interleaved with other records. Only the accessed bytes
leave the residual BSS, in the order the caller needs them. -/
theorem carve : Bss.Gaps.own (GF := GF) Allocator.allocatorGaps ⊢
    block maxPA 8 (fun _ => 0) ∗ flag 0 ∗ status Command.pa 0 ∗
    block customPA 1 (fun _ => 0) ∗ Bss.Gaps.own logGaps := by
  unfold flag status
  iintro H
  icases Bss.Gaps.carve maxPA 8 Allocator.allocatorGaps $$ H with ⟨Hmax,H⟩
  icases Bss.Gaps.carve statePA 8 maxGaps $$ H with ⟨Hstate,H⟩
  icases Bss.Gaps.carve Command.pa 4 stateGaps $$ H with ⟨Hcmd,H⟩
  icases Bss.Gaps.carve customPA 1 cmdGaps $$ H with ⟨Hbyte,H⟩
  ihave Hstate := Early.zero_word statePA 8 $$ Hstate
  ihave Hcmd := Early.zero_word Command.pa 4 $$ Hcmd
  iframe Hmax Hstate Hcmd Hbyte H

def running (P : Addr → Bool) (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  Isa.initialized P cpu ∗ owns (levels ro dt)

def kept : IProp GF := iprop%
  Reset.earlyObject ∗ status Allocator.lockPA 0 ∗
  (∃ ys : Bytes, ⌜Allocator.selected ys = true⌝ ∗ block (Allocator.lockPA+8) 56 ys) ∗
  (∃ xs ys : Bytes, ⌜fields xs ys⌝ ∗ block objectPA 16 xs ∗ block statePA 8 ys) ∗
  block isaPA 16 Isa.dataBytes ∗ status Isa.flagPA 2 ∗
  block customPA 1 (fun _ => 0) ∗ block Command.pa 4 Command.cached ∗ Bss.Gaps.own logGaps ∗
  ∃ (q : RegMap) (w u : Nat → Addr), retained q w u

theorem boot (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (ro dt xs : Bytes)
    (hr : table.matchesBytes ro = true) (P : Addr → Bool) :
    path (GF := GF) cpu c start
      iprop(Allocator.active P cpu ∗ block objectPA 16 xs ∗ Allocator.kept ro dt)
      extraRows retPC iprop(running P cpu ro dt ∗ kept) := by
  intro img ho
  unfold resumeAt Allocator.active Allocator.kept Isa.initialized Reset.earlyObject
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨⟨Hinit,Hobj,Hlog,Hlock,Hdata⟩,Hx,Hisa,Hflag,Hbss,Hm,Hret⟩,HΦ⟩
  icases Hinit with ⟨%r,%stack,%hs,Hr,Hstack⟩
  icases Hobj with ⟨%vs,%hv,Hvs,Hdone⟩
  icases carve $$ Hbss with ⟨Hmax,Hstate,Hcmd,Hbyte,Hout⟩
  obtain ⟨out,h⟩ := execute cpu hc r stack vs ro dt xs hs.1 hr
  have h := h img ho
  unfold resumeAt result at h
  have heq : owns (GF := GF) (work ro dt) = iprop(block Isa.logPA 1 (fun _ => 0) ∗
      block maxPA 8 (fun _ => 0) ∗ owns (sharedMem ro dt)) := rfl
  rw [heq] at h
  simp only [Command.memory,show Command.scratchSize = 0x30d0 by decide +kernel,
    argsMem,owns,Span.own, show block (GF := GF) earlyPA 4 (Publish.bytes 2) =
    status earlyPA 2 from rfl] at h
  iapply h
  iframe Hw Hc Hclk Hp Ht Hr Hstack Hcmd Hvs Hdone Hlog Hmax Hm Hstate Hx
  iintro Hc Hclk Hp Ht ⟨⟨%q,%ys,%buf,%hq,Hr,Hptr,Hstate⟩,Hl,Hstack,Hcmd,Hvs,Hdone,_⟩
  iapply HΦ $$ Hc Hclk Hp Ht
  unfold running kept Isa.initialized Reset.earlyObject
  iframe Hl Hlock Hdata Hisa Hflag Hbyte Hcmd Hout Hret
  isplitl [Hr Hstack]
  · iexists q, out
    iframe Hr Hstack
    ipureintro; exact ⟨hq.1.1, hq.2.2.symm ▸ hs.2⟩
  isplitl [Hvs Hdone]
  · iexists vs
    iframe Hvs Hdone
    ipureintro; exact hv
  iexists ys,buf
  iframe Hptr Hstate
  ipureintro; exact hq.2.1

end M0.Logger
