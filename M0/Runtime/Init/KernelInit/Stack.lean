import M0.Runtime.Init.KernelInit.Path
import M0.Memory.Regions.Normalize.Output

/-! The publication source and both released sets of stack slots are
now available to the next caller. The published BSS object stays live. -/
namespace M0.KernelInit
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

open M0.Rust.PostFdt

def floor := KA.stackTop - 0x3180
def stackPA := phys linked.third
def frameSP := linked.third
def bytes (w : Nat → Addr) : Bytes := fun i => nthByte (n := 8) (w (i / 8)) (i % 8)

def third (vs up : Bytes) (w : Nat → Addr) :=
  cat 0x280 (slice vs 0x2df0) (cat 0x38 (slice up 0x30e8) (bytes w))

def savedStack (r : RegMap) (vs up : Bytes) (w : Nat → Addr) :=
  cat 0x2df0 vs (store3 linked r (third vs up w))

def prologueEnd := KA.extensionInit + 0x38

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def available (vs up : Bytes) (w u : Nat → Addr) : IProp GF :=
  iprop(block floor Copy.infoSize vs ∗ Regions.Normalize.upperTail up ∗ Publish.frames w u)

theorem stackPieces (vs up : Bytes) (w u : Nat → Addr) :
    available vs up w u ⊢@{IProp GF}
      stack linked (bytes u) (slice (bytes w) 0x28) (third vs up w) ∗ block floor 0x2df0 vs := by
  have head : block floor Copy.infoSize vs ⊢@{IProp GF}
      block floor 0x2df0 vs ∗ block stackPA 0x280 (slice vs 0x2df0) :=
    (block_split floor 0x2df0 0x280 vs).1
  have hs : words savePA 9 w ⊢@{IProp GF}
      block savePA 0x28 (bytes w) ∗ block (phys linked.second) 0x20 (slice (bytes w) 0x28) :=
    (words_block savePA 9 w).trans (block_split savePA 0x28 0x20 (bytes w)).1
  have ht : words Publish.outerPA 2 u ⊢@{IProp GF}
      block (phys linked.first) 0x10 (bytes u) := words_block Publish.outerPA 2 u
  have join : block stackPA 0x280 (slice vs 0x2df0) ∗
      Regions.Normalize.upperTail up ∗ block savePA 0x28 (bytes w) ⊢@{IProp GF}
        block (phys linked.third) 0x2e0 (third vs up w) :=
    (sep_mono_right (block_cat (KA.stackTop - 0x110) 0x38 0x28
      (slice up 0x30e8) (bytes w)).2).trans
        (block_cat stackPA 0x280 0x60 (slice vs 0x2df0) _).2
  unfold available Publish.frames stack
  iintro ⟨Hv,Hu,Hs,Ht⟩
  icases head $$ Hv with ⟨Hl,Hx⟩
  icases hs $$ Hs with ⟨Hz,Hy⟩
  iframe Hl Hy
  isplitl [Ht]
  · iapply ht $$ Ht
  iapply join
  iframe Hx Hu Hz

def retained (r : RegMap) (w u : Nat → Addr) : IProp GF := iprop%
  block (phys linked.first) 0x10 (store1 linked r (bytes u)) ∗
  block (phys linked.second) 0x20 (store2 linked r (slice (bytes w) 0x28))

theorem prepared (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)
    (hs : r.get 2 = Rust.stackVA) (vs up : Bytes) (w u : Nat → Addr) :
    path (GF := GF) cpu c Publish.caller iprop(gprFile cpu r ∗ available vs up w u)
      (rows linked) prologueEnd
      iprop(gprFile cpu (thirdRegs linked r) ∗
        block floor 0x30d0 (savedStack r vs up w) ∗ retained r w u) := by
  have h := enterAt cpu hc placed r hs (bytes u) (slice (bytes w) 0x28) (third vs up w)
  let low := block (GF := GF) floor 0x2df0 vs
  refine (h.frame low).consequence ?_ ?_
  · refine (sep_mono_right (stackPieces vs up w u)).trans ?_
    iintro ⟨Hr,Hs,Hl⟩
    iframe Hr Hs Hl
  · have join : block floor 0x2df0 vs ∗
        block (phys linked.third) 0x2e0 (store3 linked r (third vs up w)) ⊢@{IProp GF}
          block floor 0x30d0 (savedStack r vs up w) :=
      (block_cat floor 0x2df0 0x2e0 vs _).2
    unfold stack retained low
    iintro ⟨⟨Hr,Hx,Hy,Hz⟩,Hl⟩
    iframe Hr Hx Hy
    iapply join
    iframe Hl Hz

end M0.KernelInit
