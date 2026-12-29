import M0.Runtime.Format.Allocator
import M0.Runtime.Kspace.Link

/-! On the fully mapped branch enter page-table construction. Preserve
the two earlier stopping conditions and their exact memory on failure. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 2900000

def kspacePC (b : BootConfig) :=
  if mappedAll b then Kspace.Cache.Enter.exitPC else borrowPC b

def kspacePost (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (tree : Tree.Model) : Prop :=
  ∃ u, allocatorPost img b s u r tree ∧ if mappedAll b then Kspace.Post img u t else t = u

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {img : Image} {cpu : CPU} {cfg : MConf} {K F : IProp GF} {vec : PAddr}
    {b : BootConfig} {s t : State} {r : FreeRAM} {tree : Tree.Model}

theorem toKspace (session : Console.Log.Session cpu cfg K vec F img)
    (code : Kspace.ImageOK img) (p : Allocation.Plan b)
    (ram : b.ram.Within machine.ram) (prev : metadataPost img b s t r tree)
    (cache : mappedAll b → Kspace.Cache.Seed img t.mem) :
    windows img Console.program.rows ∗ sConf cpu (DFrac.own 1) cfg ∗ clockCells cpu ∗
      pcIs cpu (metadataPC b) ∗ metadataToken b cpu ∗ t.own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt (metadataToken b cpu) cpu cfg (kspacePC b)
        iprop(∃ z : State, ⌜kspacePost img b s z r tree⌝ ∗ z.own cpu ∗ Sbi.trap cpu vec ∗ F)
      ⊢ wpLoop cpu := by
  have run := toAllocator session code.account p ram prev cache
  unfold Binary.resumeAt at run ⊢
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Ht,Htrap,HF,HΦ⟩
  iapply run
  iframe Hw Hc Hclk Hp HT Ht Htrap HF
  iintro Hc Hclk Hp HT ⟨%u,%result,Hu,Htrap,HF⟩
  by_cases all : mappedAll b
  · have ready : FrameAllocator.Drain.Returned img u ∧ Kspace.Cache.Seed img u.mem := by
      obtain ⟨_,_,path⟩ := result
      rw [ite_eq_left all] at path
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,returned⟩ := path
      exact returned
    have call := Kspace.valid (metadataSession b session) code ready.1 ready.2
    rw [allocatorPC,ite_eq_left all,kspacePC,ite_eq_left all]
    unfold Binary.resumeAt at call
    iapply call
    iframe Hw Hc Hclk Hp HT Hu Htrap HF
    iintro Hc Hclk Hp HT ⟨%v,%nextStep,Hv,Htrap,HF⟩
    iapply HΦ $$ Hc Hclk Hp HT
    iexists v
    iframe Hv Htrap HF
    ipureintro
    exact ⟨u,result,by rw [ite_eq_left all]; exact nextStep⟩
  rw [allocatorPC,ite_eq_right all,kspacePC,ite_eq_right all]
  iapply HΦ $$ Hc Hclk Hp HT
  iexists u
  iframe Hu Htrap HF
  ipureintro
  exact ⟨u,result,by rw [ite_eq_right all]⟩

end M0.Runtime.Input
