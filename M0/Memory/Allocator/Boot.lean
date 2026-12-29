import M0.Runtime.Geometry.Selection
import M0.Runtime.Init.KernelInit

/-! Supply the allocator lock from BSS and the record array from the
second Once. Restore ownership of the stack after the call. -/
namespace M0.Allocator
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384


open M0.Rust.PostFdt Regions KernelInit KernelInit.Isa

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

abbrev lockGaps := Bss.Gaps.remove lockPA 4 isaGaps
abbrev allocatorGaps := Bss.Gaps.remove (lockPA + 8) 56 lockGaps

theorem carve :
    restBss (GF := GF) ⊢
      status lockPA 0 ∗ block (lockPA + 8) 56 (fun _ => 0) ∗ Bss.Gaps.own allocatorGaps := by
  unfold restBss status
  iintro H
  icases Bss.Gaps.carve lockPA 4 isaGaps $$ H with ⟨Hlock,H⟩
  icases Bss.Gaps.carve (lockPA + 8) 56 lockGaps $$ H with ⟨Hdata,H⟩
  ihave Hlock := Early.zero_word lockPA 4 $$ Hlock
  iframe Hlock Hdata H

def kept (ro dt : Bytes) : IProp GF := iprop%
  block isaPA 16 dataBytes ∗ status flagPA 2 ∗ Bss.Gaps.own allocatorGaps ∗
  owns (sharedMem ro dt) ∗ ∃ (q : RegMap) (w u : Nat → Addr), retained q w u

def active (P : Addr → Bool) (cpu : CPU) : IProp GF := iprop%
  initialized P cpu ∗ Reset.earlyObject ∗ block logPA 1 (fun _ => 0) ∗
  status lockPA 0 ∗ ∃ ys : Bytes, ⌜selected ys = true⌝ ∗ block (lockPA+8) 56 ys

theorem boot (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (ro dt : Bytes) (P : Addr → Bool) :
    path (GF := GF) cpu c callPC iprop(initialized P cpu ∗ Reset.earlyObject ∗ preserved ro dt)
      extraRows retPC iprop(active P cpu ∗ kept ro dt) := by
  intro img ho
  have eq : floor + BitVec.ofNat 64 0x3030 = phys Allocator.sp := by decide +kernel
  have hb (vs : Bytes) : block (GF := GF) floor 0x30d0 vs ⊢
      block floor 0x3030 vs ∗ block (phys Allocator.sp) 0xa0 (slice vs 0x3030) := by
    rw [← eq]
    exact (block_split floor 0x3030 0xa0 vs).1
  have hj (vs xs : Bytes) :
      block floor 0x3030 vs ∗ block (phys Allocator.sp) 0xa0 xs ⊢@{IProp GF}
      block floor 0x30d0 (cat 0x3030 vs xs) := by
    rw [← eq]
    exact (block_cat floor 0x3030 0xa0 vs xs).2
  unfold resumeAt preserved initialized Reset.earlyObject globals
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨Hinit,Hobj,⟨Hisa,Hflag,Hlog,Hbss⟩,Hm,Hret⟩,HΦ⟩
  icases Hinit with ⟨%r,%xs,%hs,Hr,Hstack⟩
  icases Hobj with ⟨%vs,%hv,Hvs,Hdone⟩
  icases (hb xs) $$ Hstack with ⟨Hlow,Hup⟩
  icases carve $$ Hbss with ⟨Hlock,Hdata,Hout⟩
  have h := allocate cpu hc r hs.1 (slice xs 0x3030) vs hv img ho
  unfold resumeAt result at h
  simp only [tableMem, owns, Span.own, show block (GF := GF) earlyPA 4 (Publish.bytes 2) =
    status earlyPA 2 from rfl] at h
  iapply h
  iframe Hw Hc Hclk Hp Ht Hr Hup Hlock Hdata Hvs Hdone Hlog
  iintro Hc Hclk Hp Ht ⟨%q,%ys,%buf,%hq,Hr,Hup,Hlock,Hdata,Hvs,Hdone,Hlog,_⟩
  iapply HΦ $$ Hc Hclk Hp Ht
  unfold active kept Reset.earlyObject initialized
  iframe Hisa Hflag Hout Hm Hret Hlog Hlock
  isplitl [Hr Hlow Hup]
  · iexists q, cat 0x3030 xs ys
    iframe Hr
    isplit
    · ipureintro; exact ⟨hq.1, hq.2.2.symm ▸ hs.2⟩
    iapply hj
    iframe Hlow Hup
  isplitl [Hvs Hdone]
  · iexists vs
    iframe Hvs Hdone
    ipureintro; exact hv
  iexists buf
  iframe Hdata
  ipureintro; exact hq.2.1

end M0.Allocator
