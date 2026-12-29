import M0.Runtime.Allocation.Memset.Path

/-! Lend a contiguous destination span to memset and return it separately.
The temporary span is removed before resuming the caller. -/
namespace M0.Runtime.Allocation.Memset
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

open Iris Iris.BI Iris.ProofMode

variable {bank : RamBank} {a ra : PAddr} {n : Nat} {s : State}

theorem Region.page {b : BootConfig} {spill : Bool} (p : Plan b spill) (h : Page b a) :
    Region b.ram a 4096 :=
  ⟨⟨Nat.le_trans (Nat.le_of_lt p.bottom) h.low,h.high⟩,h.bound,
    by have := h.aligned; omega,by decide,by decide⟩

def lend (s : State) (a : PAddr) (n : Nat) (f : Bytes) : State :=
  ⟨s.regs,⟨a,n,f⟩ :: s.mem⟩

private theorem space (p : Region bank a n) (s : State) (f : Bytes) :
    Space (lend s a n f).mem a n := by
  intro i hi
  exact ⟨_,(head_word (p.cover f hi)).mpr rfl⟩

private theorem allZero {m : Memory} {f : Bytes} (p : Region bank a n)
    (clear : ∀ i < n / 8, Report.Word (⟨a,n,f⟩ :: m) (wordAt a i) 8 0) :
    ∀ j < n, f j = 0 := by
  intro j hj
  have whole := p.complete
  have hi : j/8 < n/8 := by omega
  have hz := (head_word (p.cover f hi)).mp (clear _ hi)
  simp only [Span.read,Span.offset,p.cell (Nat.le_of_lt hi),Nat.add_sub_cancel_left] at hz
  have byte := nth_read f (8 * (j/8)) 8 (j%8) (by omega)
  rw [hz,show 8 * (j/8) + j%8 = j by omega] at byte
  rw [← byte]
  simp [nthByte]

theorem isolated (p : Region bank a n) (args : Args s.regs a ra n)
    (even : jumpPc ra = ra) (f : Bytes) :
    ∃ t g, Trace bank fillStart (lend s a n f) (4+n/8+3) ra (lend t a n g) ∧
      Post s t ∧ ∀ j < n, g j = 0 := by
  obtain ⟨⟨r,m⟩,trace,keep,cleared⟩ := run p args even (space p s f)
  obtain ⟨g,hg⟩ := cleared.frame f s.mem rfl
  change m = ⟨a,n,g⟩ :: s.mem at hg
  subst m
  exact ⟨⟨r,s.mem⟩,g,trace,⟨rfl,keep⟩,allZero p cleared.zero⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : bank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Region bank a n) (args : Args s.regs a ra n) (even : jumpPc ra = ra) (f : Bytes) :
    (contract (GF := GF) cpu s a ra n f).Valid phys K cpu cfg := by
  obtain ⟨t,g,trace,post,zero⟩ := isolated p args even f
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence (trace.path cpu hc covered access)
  · unfold lend State.own
    simp only [owns,Span.own]
    iintro ⟨⟨Hr,Hm⟩,Hpage⟩
    iframe Hr Hpage Hm
  unfold lend State.own
  simp only [owns,Span.own]
  iintro ⟨Hr,Hpage,Hm⟩
  iexists t
  iframe Hr Hm
  isplit
  · ipureintro
    exact post
  iapply block_congr zero $$ Hpage

end M0.Runtime.Allocation.Memset
