import M0.Runtime.Format.Allocator
import M0.Runtime.Kspace.Table.Boot.Link

/-! On the fully mapped branch enter page-table construction. Preserve
the two earlier stopping conditions and their exact memory on failure. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 2900000

def batchPC (b : BootConfig) :=
  if mappedAll b then Kspace.Refill.target b else borrowPC b

def batchPost (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (tree : Tree.Model) : Prop :=
  ∃ u, allocatorPost img b s u r tree ∧ if mappedAll b then Kspace.Refill.Complete img b u t else t = u

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {img : Image} {cpu : CPU} {cfg : MConf} {K F : IProp GF} {vec : PAddr}
    {b : BootConfig} {s t : State} {r : FreeRAM} {tree : Tree.Model}

theorem toBatch (session : Console.Log.Session cpu cfg K vec F img)
    (code : Kspace.ImageOK img) (p : Allocation.Plan b)
    (ram : b.ram.Within machine.ram) (prev : metadataPost img b s t r tree)
    (cache : mappedAll b → Kspace.Cache.Live img b t.mem) :
    windows img Console.program.rows ∗ sConf cpu (DFrac.own 1) cfg ∗ clockCells cpu ∗
      pcIs cpu (metadataPC b) ∗ metadataToken b cpu ∗ t.own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt (metadataToken b cpu) cpu cfg (batchPC b)
        iprop(∃ z : State, ⌜batchPost img b s z r tree⌝ ∗ z.own cpu ∗ Sbi.trap cpu vec ∗ F)
      ⊢ wpLoop cpu := by
  have run := toAllocator session code.account p ram prev cache
  unfold Binary.resumeAt at run ⊢
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Ht,Htrap,HF,HΦ⟩
  iapply run
  iframe Hw Hc Hclk Hp HT Ht Htrap HF
  iintro Hc Hclk Hp HT ⟨%u,%result,Hu,Htrap,HF⟩
  by_cases all : mappedAll b
  · have ready := Kspace.Refill.source p all result
    have live := metadataSession b session
    have call := Kspace.valid live code ready.returned ready.cache.seed
    rw [allocatorPC,ite_eq_left all,batchPC,ite_eq_left all]
    unfold Binary.resumeAt at call
    iapply call
    iframe Hw Hc Hclk Hp HT Hu Htrap HF
    iintro Hc Hclk Hp HT ⟨%v,%nextStep,Hv,Htrap,HF⟩
    have token : Tree.token (GF := GF) cpu b Pointer.bothDone.atLevel = metadataToken b cpu :=
      (ite_eq_left all).symm
    have path := Kspace.Refill.complete (rsw := Pointer.bothDone.atLevel) cpu live.cfg
      Console.imageWithin p all.1 ram ready code nextStep
    rw [token] at path
    have lookup := path img
      (Early.codeOK_subset img session.code.programCode.instructions Kspace.Refill.fullRows)
    icases Replay.Program.subsetWindows (GF := GF) img Kspace.Refill.fullRows $$ Hw with Hlookup
    unfold Binary.resumeAt at lookup
    iapply lookup
    iframe Hlookup Hc Hclk Hp HT Hv
    iintro Hc Hclk Hp HT ⟨%z,%found,Hz⟩
    iapply HΦ $$ Hc Hclk Hp HT
    iexists z
    iframe Hz Htrap HF
    ipureintro
    exact ⟨u,result,by rw [ite_eq_left all]; exact found⟩
  rw [allocatorPC,ite_eq_right all,batchPC,ite_eq_right all]
  iapply HΦ $$ Hc Hclk Hp HT
  iexists u
  iframe Hu Htrap HF
  ipureintro
  exact ⟨u,result,by rw [ite_eq_right all]⟩

open Kspace.Table

def kspacePC (b : BootConfig) :=
  if Boot.active b then Boot.exitPC b (Kspace.Refill.block b) else batchPC b

def kspacePost (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (tree : Tree.Model) :=
  ∃ u, batchPost img b s u r tree ∧ Boot.Outcome img b u t r

variable {dt : File} {pa : PAddr} {fw : Nat} (i : Input machine dt pa fw)

def kspacePool (real : BootImage) (r : FreeRAM) (tree : Tree.Model) : IProp GF :=
  if Boot.active i.config then iprop(
    bytesPointsTo (KA.bootL3+0xff8) 8 (DFrac.own 1) 0 ∗ Boot.resources i.config real r (Kspace.Refill.block i.config))
  else i.metadataPool real r tree

theorem toKspace (session : Console.Log.Session cpu cfg K vec F img)
    (code : Kspace.ImageOK img) (p : Allocation.Plan i.config)
    (prev : metadataPost img i.config s t r tree) (real : BootImage)
    (cache : mappedAll i.config → Kspace.Cache.Live img i.config t.mem)
    (kernel : mappedAll i.config → KernelFields.Seed s) :
    windows img Console.program.rows ∗ sConf cpu (DFrac.own 1) cfg ∗ clockCells cpu ∗
      pcIs cpu (metadataPC i.config) ∗ metadataToken i.config cpu ∗ t.own cpu ∗
      i.metadataPool real r tree ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt (metadataToken i.config cpu) cpu cfg (kspacePC i.config)
        iprop(∃ z : State, ⌜kspacePost img i.config s z r tree⌝ ∗ z.own cpu ∗
          i.kspacePool real r tree ∗ Sbi.trap cpu vec ∗ F)
      ⊢ wpLoop cpu := by
  have batch := toBatch session code p i.supported.bank prev cache
  unfold Binary.resumeAt at batch ⊢
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Ht,Hpool,Htrap,HF,HΦ⟩
  iapply batch
  iframe Hw Hc Hclk Hp HT Ht Htrap HF
  iintro Hc Hclk Hp HT ⟨%u,%result,Hu,Htrap,HF⟩
  by_cases yes : Boot.active i.config
  · have whole := result
    obtain ⟨v,history,post⟩ := result
    rw [ite_eq_left yes.1] at post
    have call := Boot.complete (rsw := Pointer.bothDone.atLevel) cpu session.cfg
      Console.imageWithin p yes.1.1 i.supported.bank yes code history (kernel yes.1) post real
    have token : Tree.token (GF := GF) cpu i.config Pointer.bothDone.atLevel =
        metadataToken i.config cpu := (ite_eq_left yes.1).symm
    rw [token] at call
    have run := call img (Early.codeOK_subset img session.code.programCode.instructions Boot.windows)
    icases Replay.Program.subsetWindows (GF := GF) img Boot.windows $$ Hw with Hcode
    unfold Binary.resumeAt at run
    rw [batchPC,ite_eq_left yes.1,Boot.entry yes,kspacePC,ite_eq_left yes,
      kspacePool,ite_eq_left yes,metadataPool,ite_eq_left yes.1]
    icases Hpool with ⟨Hlast,Hfree⟩
    iapply run
    iframe Hcode Hc Hclk Hp HT Hu Hfree
    iintro Hc Hclk Hp HT ⟨%z,%final,Hz,Hpool⟩
    iapply HΦ $$ Hc Hclk Hp HT
    iexists z
    iframe Hz Hlast Hpool Htrap HF
    ipureintro
    exact ⟨u,whole,final⟩
  rw [kspacePC,ite_eq_right yes,kspacePool,ite_eq_right yes]
  iapply HΦ $$ Hc Hclk Hp HT
  iexists u
  iframe Hu Hpool Htrap HF
  ipureintro
  exact ⟨u,result,by rw [Boot.Outcome,ite_eq_right yes]⟩

end M0.Runtime.Input
