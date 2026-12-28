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

def outside : IProp GF := iprop%
  Bss.zeroRange (flagPA + 4) lockPA ∗ Bss.zeroRange (lockPA + 4) (lockPA + 8) ∗
  Bss.zeroRange (lockPA + 64) (KA.highPA KA.earlyInfo)

theorem carve :
    Bss.zeroRange (GF := GF) (flagPA + 4) (KA.highPA KA.earlyInfo) ⊢
      status lockPA 0 ∗ block (lockPA + 8) 56 (fun _ => 0) ∗ outside := by
  have ha := Bss.zero_split (GF := GF) (flagPA + 4) lockPA (KA.highPA KA.earlyInfo)
  have hb := Bss.zero_split (GF := GF) lockPA (lockPA + 4) (KA.highPA KA.earlyInfo)
  have hd := Bss.zero_split (GF := GF) (lockPA + 4) (lockPA + 8) (KA.highPA KA.earlyInfo)
  have he := Bss.zero_split (GF := GF) (lockPA + 8) (lockPA + 64) (KA.highPA KA.earlyInfo)
  have ht : Bss.zeroRange (GF := GF) (lockPA+8) (lockPA+64) =
      block (lockPA+8) 56 (fun _ => 0) := by
    rw [Bss.zeroRange, show (lockPA+64).toNat - (lockPA+8).toNat = 56 by decide +kernel]
  rw [ht] at he
  have hlock : Bss.zeroRange (GF := GF) lockPA (lockPA+4) ⊢ status lockPA 0 :=
    Bss.zero_range_word _ _ 4
  unfold outside
  iintro H
  icases ha $$ H with ⟨Ha,H⟩
  icases hb $$ H with ⟨Hb,H⟩
  icases hd $$ H with ⟨Hd,H⟩
  icases he $$ H with ⟨He,H⟩
  iframe Ha Hd He H
  iapply hlock $$ Hb

def kept (ro dt : Bytes) : IProp GF := iprop%
  block isaPA 16 dataBytes ∗ status flagPA 2 ∗
  Bss.zeroRange Bss.startPA logPA ∗ Bss.zeroRange (logPA + 1) globalPA ∗
  Bss.zeroRange (oncePA + 4) isaPA ∗ outside ∗ Bss.zeroRange (earlyPA + 4) Bss.endPA ∗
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
  unfold resumeAt preserved initialized Reset.earlyObject globals restBss
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨Hinit,Hobj,⟨Hisa,Hflag,Hlog,Ha,Hb,Hd,He,Hg⟩,Hm,Hret⟩,HΦ⟩
  icases Hinit with ⟨%r,%xs,%hs,Hr,Hstack⟩
  icases Hobj with ⟨%vs,%hv,Hvs,Hdone⟩
  icases (hb xs) $$ Hstack with ⟨Hlow,Hup⟩
  icases carve $$ He with ⟨Hlock,Hdata,Hout⟩
  have h := allocate cpu hc r hs.1 (slice xs 0x3030) vs hv img ho
  unfold resumeAt result at h
  simp only [tableMem, owns, Span.own, show block (GF := GF) earlyPA 4 (Publish.bytes 2) =
    status earlyPA 2 from rfl] at h
  iapply h
  iframe Hw Hc Hclk Hp Ht Hr Hup Hlock Hdata Hvs Hdone Hlog
  iintro Hc Hclk Hp Ht ⟨%q,%ys,%buf,%hq,Hr,Hup,Hlock,Hdata,Hvs,Hdone,Hlog,_⟩
  iapply HΦ $$ Hc Hclk Hp Ht
  unfold active kept Reset.earlyObject initialized
  iframe Hisa Hflag Ha Hb Hd Hout Hg Hm Hret Hlog Hlock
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
