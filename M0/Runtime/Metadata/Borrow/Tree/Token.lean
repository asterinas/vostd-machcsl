import M0.Runtime.Metadata.Borrow.Tree.Cache
import M0.Boot.Paging.Token

/-! Ownership of the finished descriptor mappings. Hardware can set A/D
bits independently in each leaf, without changing the mapped frames,
permissions or boot mappings. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation Captured LeanRV64D M0.Mapped
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000

structure Live (b : BootConfig) (m : Model) (content : Nat → PAddr) : Prop where
  uniform : Uniform b (Demand.total b) m content
  value : ∀ i < Descriptor.pages b, ∃ a d, content i.toNat = (mapping b i).word a d

variable {b : BootConfig} {m : Model} {i word : PAddr} {t : Top} {u : Middle} {f : Leaf}
    {content : Nat → PAddr}

theorem Live.initial (p : Plan b) (cov : Descriptor.covered b)
    (h : Uniform b (Demand.total b) m (contents b word)) :
    Live b m (contents b word) := by
  refine ⟨h,fun i hi => ⟨ad word,ad word,?_⟩⟩
  rw [contents,BitVec.ofNat_toNat,BitVec.setWidth_eq,word_eq]
  exact encoded (descriptorPage p cov hi) word

theorem Live.replace (h : Live b m content) (p : Plan b) (cov : Descriptor.covered b)
    (hi : i < Descriptor.pages b) (path : Frames b m (target b i) t u f)
    (a d : BitVec 1) :
    Live b (putValue t u f (target b i) ((mapping b i).word a d))
      (setWord content i.toNat ((mapping b i).word a d)) := by
  refine ⟨h.uniform.replace ((loopBound p.valid).mp hi) (route p cov hi) path _,?_⟩
  intro j hj
  unfold setWord
  split
  · next eq =>
      obtain rfl := BitVec.eq_of_toNat_eq eq
      exact ⟨a,d,rfl⟩
  exact h.value j hj

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  {cfg : MConf} {rsw : Nat → BitVec 2} {cpu : CPU}

def token (cpu : CPU) (b : BootConfig) (rsw : Nat → BitVec 2) : IProp GF := iprop%
  ∃ m content, ⌜Live b m content⌝ ∗ own m ∗ withRSW cpu rsw (accept b m)

theorem activate (cpu : CPU) (rsw : Nat → BitVec 2) (p : Plan b) (cov : Descriptor.covered b)
    (h : Uniform b (Demand.total b) m (contents b word)) :
    withRSW (GF := GF) cpu rsw ∗ own m ⊢ token cpu b rsw := by
  unfold token withRSW PagingMode.bootDual
  iintro ⟨⟨Hctx,Hh,Hl,%tlb,Htlb,%tr⟩,Hm⟩
  iexists m,contents b word
  iframe Hm Hctx Hh Hl
  isplitr
  · ipureintro
    exact Live.initial p cov h
  iexists tlb
  iframe Htlb
  ipureintro
  exact start b m tr

private theorem retained {va pa : PAddr} {acc : MemoryAccessType mem_payload}
    (rule : ∀ m, transSpecA cpu cfg (withRSW (GF := GF) cpu rsw (accept b m)) va acc pa) :
    transSpecA cpu cfg (token (GF := GF) cpu b rsw) va acc pa := by
  intro Φ
  unfold token
  iintro ⟨Hc,⟨%m,%content,%live,Hm,Hboot⟩,HΦ⟩
  iapply rule m Φ
  iframe Hc Hboot
  iintro Hc Hboot
  iapply HΦ $$ Hc [Hm Hboot]
  iexists m,content
  iframe Hm Hboot
  ipureintro
  exact live

theorem access [BootWindow] (cpu : CPU) (hc : Config (GF := GF) cfg)
    (b : BootConfig) (rsw : Nat → BitVec 2) :
    Access cpu cfg (token (GF := GF) cpu b rsw) := by
  refine ⟨?_,fun va pa acc ha hr => retained fun _ => translateWith rsw cpu hc va pa acc ha hr,
    fun va pa acc ha hr => retained fun _ => translateLinearWith rsw cpu hc va pa acc ha hr⟩
  unfold token withRSW PagingMode.bootDual
  iintro ⟨%m,%content,%live,Hm,Hctx,Hboot⟩
  iframe Hctx
  iintro Hctx
  iexists m,content
  iframe Hm Hctx Hboot
  ipureintro
  exact live

end M0.Runtime.Metadata.Borrow.Tree
