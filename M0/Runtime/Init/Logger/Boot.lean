import M0.Runtime.Init.Logger.Execute
import M0.Memory.Allocator

/-! Relate the state and maximum-level slots to the last bytes of
BSS. The data object is taken separately from the loaded image. -/
namespace M0.Logger
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384


open M0.Rust.PostFdt KernelInit

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def rest : IProp GF := iprop%
  Bss.zeroRange (earlyPA + 4) maxPA ∗ Bss.zeroRange (statePA + 8) Bss.endPA

theorem carve : Bss.zeroRange (GF := GF) (earlyPA + 4) Bss.endPA ⊢
    block maxPA 8 (fun _ => 0) ∗ flag 0 ∗ rest := by
  have h1 := Bss.zero_split (GF := GF) (earlyPA + 4) maxPA Bss.endPA
  have h2 := Bss.zero_split (GF := GF) maxPA statePA Bss.endPA
  have h3 := Bss.zero_split (GF := GF) statePA (statePA+8) Bss.endPA
  have ht : Bss.zeroRange (GF := GF) maxPA statePA = block maxPA 8 (fun _ => 0) := by
    rw [Bss.zeroRange, show statePA.toNat - maxPA.toNat = 8 by decide +kernel]
  rw [ht] at h2
  have hf : Bss.zeroRange (GF := GF) statePA (statePA+8) ⊢ flag 0 :=
    Bss.zero_range_word _ _ 8
  unfold rest
  iintro H
  icases h1 $$ H with ⟨Ha,H⟩
  icases h2 $$ H with ⟨Hb,H⟩
  icases h3 $$ H with ⟨Hd,H⟩
  iframe Ha Hb H
  iapply hf $$ Hd

def outside : IProp GF := iprop%
  Bss.zeroRange (oncePA + 4) Command.pa ∗ block Command.pa 4 Command.cached ∗
  Bss.zeroRange (Command.pa + 4) Allocator.lockPA ∗
  Bss.zeroRange (Allocator.lockPA + 4) (Allocator.lockPA + 8) ∗
  Bss.zeroRange (Allocator.lockPA + 64) (KA.highPA KA.earlyInfo)

def running (P : Addr → Bool) (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  Isa.initialized P cpu ∗ owns (levels ro dt)

def kept : IProp GF := iprop%
  Reset.earlyObject ∗ status Allocator.lockPA 0 ∗
  (∃ ys : Bytes, ⌜Allocator.selected ys = true⌝ ∗ block (Allocator.lockPA+8) 56 ys) ∗
  (∃ xs ys : Bytes, ⌜fields xs ys⌝ ∗ block objectPA 16 xs ∗ block statePA 8 ys) ∗
  block isaPA 16 Isa.dataBytes ∗ status Isa.flagPA 2 ∗
  Bss.zeroRange Bss.startPA isaPA ∗ Bss.zeroRange (logPA + 1) globalPA ∗
  Bss.zeroRange (Isa.flagPA + 4) logPA ∗ outside ∗ rest ∗
  ∃ (q : RegMap) (w u : Nat → Addr), retained q w u

theorem boot (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (ro dt xs : Bytes)
    (hr : table.matchesBytes ro = true) (P : Addr → Bool) :
    path (GF := GF) cpu c start
      iprop(Allocator.active P cpu ∗ block objectPA 16 xs ∗ Allocator.kept ro dt)
      extraRows retPC iprop(running P cpu ro dt ∗ kept) := by
  intro img ho
  unfold resumeAt Allocator.active Allocator.kept Isa.initialized Reset.earlyObject
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨⟨Hinit,Hobj,Hlog,Hlock,Hdata⟩,Hx,Hisa,Hflag,Ha,Hb,Hd,He,Hg,Hm,Hret⟩,HΦ⟩
  icases Hinit with ⟨%r,%stack,%hs,Hr,Hstack⟩
  icases Hobj with ⟨%vs,%hv,Hvs,Hdone⟩
  icases carve $$ Hg with ⟨Hmax,Hstate,Hout⟩
  have ha := Bss.zero_split (GF := GF) (oncePA + 4) Command.pa Allocator.lockPA
  have hb := Bss.zero_split (GF := GF) Command.pa (Command.pa + 4) Allocator.lockPA
  have hz : Bss.zeroRange (GF := GF) Command.pa (Command.pa + 4) ⊢ status Command.pa 0 :=
    Bss.zero_range_word _ _ 4
  unfold Allocator.outside
  icases He with ⟨He,Hlck,Hend⟩
  icases ha $$ He with ⟨He,Hu⟩
  icases hb $$ Hu with ⟨Hu,Hgap⟩
  icases hz $$ Hu with Hcmd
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
  unfold running kept outside Isa.initialized Reset.earlyObject
  rw [show logPA = Isa.logPA from rfl]
  iframe Hl Hlock Hdata Hisa Hflag Ha Hb Hd He Hcmd Hgap Hlck Hend Hout Hret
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
