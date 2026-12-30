import M0.Runtime.FrameAllocator.GP
import M0.Runtime.Kspace.FromAllocator
import M0.Runtime.Kspace.Cache.Preserve
import M0.Runtime.FrameAllocator.Drain.Link

/-! Submit every nonempty interval selected by the actual allocator
iterators. Early exits during descriptor mapping retain the exact
failure PC, live translation state and memory. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format Metadata.Borrow
open FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 5600000

def allocatorPC (b : BootConfig) :=
  if mappedAll b then Take.returnPC else borrowPC b

def allocatorPost (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (tree : Tree.Model) : Prop :=
  ∃ q, borrowPost b s q r tree ∧ if mappedAll b then
    ∃ u v w z a, Used b q u r ∧ Begin.Post b (Mapping.remaining b) u v ∧
      Submit.Post b (Mapping.remaining b) img v w ∧ FirstLog.Post b (Mapping.remaining b) img v z ∧
      Account.Post img w z a b.base KA.linked.physBase ∧
      Drain.Complete b img (Mapping.remaining b) u.regs a t ∧ Drain.Returned img t ∧
        Kspace.Cache.Live img b t.mem (Kspace.Cache.credited img b (Mapping.remaining b))
  else t = q

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {img : Image} {cpu : CPU} {cfg : MConf} {K F : IProp GF} {vec : PAddr}
    {b : BootConfig} {s t : State} {r : FreeRAM} {tree : Tree.Model}

theorem metadataSession (b : BootConfig) (session : Console.Log.Session cpu cfg K vec F img) :
    Console.Log.Session cpu cfg (metadataToken b cpu) vec F img :=
  ⟨fun _ hc => metadataAccess b cpu hc,session.service,session.direct,session.cfg,
    session.ready,session.same,session.code⟩

theorem toAllocator (session : Console.Log.Session cpu cfg K vec F img)
    (code : FrameAllocator.Account.ImageOK img) (p : Allocation.Plan b)
    (ram : b.ram.Within machine.ram) (prev : metadataPost img b s t r tree)
    (cache : mappedAll b → Kspace.Cache.Live img b t.mem) :
    windows img Console.program.rows ∗ sConf cpu (DFrac.own 1) cfg ∗ clockCells cpu ∗
      pcIs cpu (metadataPC b) ∗ metadataToken b cpu ∗ t.own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt (metadataToken b cpu) cpu cfg (allocatorPC b)
        iprop(∃ z : State, ⌜allocatorPost img b s z r tree⌝ ∗ z.own cpu ∗ Sbi.trap cpu vec ∗ F)
      ⊢ wpLoop cpu := by
  obtain ⟨q,prior,reached⟩ := prev
  by_cases all : mappedAll b
  · rw [ite_eq_left all] at reached
    obtain ⟨u,v,used,beginStep,call⟩ := reached
    obtain ⟨w,_,iter,record,log⟩ := call.trace
    have gp := iter.gp.trans (metadataGP all prior used beginStep)
    have live := metadataSession b session
    have run := Account.valid live code gp iter.globals (BitVec.le_of_lt iter.ordered)
      record log call.stack (Advance.firstRange p)
    simp only [allocatorPC,metadataPC,ite_eq_left all]
    unfold Binary.resumeAt at run ⊢
    iintro ⟨#Hw,Hc,Hclk,Hp,HT,Ht,Htrap,HF,HΦ⟩
    iapply run
    iframe Hw Hc Hclk Hp HT Ht Htrap HF
    iintro Hc Hclk Hp HT ⟨%z,%charged,Hz,Htrap,HF⟩
    have fields := (used.returned p).published
    have pub : Metadata.Track.Published (Metadata.Track.region b) z.mem :=
      ⟨charged.keep (call.keep (beginStep.keep fields.beginAt)),
        charged.keep (call.keep (beginStep.keep fields.endAt))⟩
    have state := charged.classified p (call.classified p beginStep.frames)
    have ready := Drain.initial p used.supply (used.returned p).sp beginStep iter call.stack charged pub state
    have suffix : (Advance.first b :: (Advance.schedule b (Mapping.remaining b)).tail) <:+
        Advance.schedule b (Mapping.remaining b) := by
      rw [Drain.schedule_eq p used.supply]
      exact List.suffix_rfl
    have token : Tree.token (GF := GF) cpu b Pointer.bothDone.atLevel = metadataToken b cpu :=
      (ite_eq_left all).symm
    rw [← token] at live
    have start := Drain.valid live code p all.1 ram used.supply ready suffix
    rw [token] at start
    unfold Binary.resumeAt at start
    iapply start
    iframe Hw Hc Hclk Hp HT Hz Htrap HF
    iintro Hc Hclk Hp HT ⟨%last,%complete,Hlast,Htrap,HF⟩
    iapply HΦ $$ Hc Hclk Hp HT
    iexists last
    iframe Hlast Htrap HF
    ipureintro
    refine ⟨q,prior,?_⟩
    rw [ite_eq_left all]
    exact ⟨u,v,w,t,z,used,beginStep,iter,call,charged,complete,complete.kspace p used.supply ready suffix,
      (cache all).publish p used.supply charged complete⟩
  rw [ite_eq_right all] at reached
  simp only [allocatorPC,metadataPC,ite_eq_right all]
  unfold Binary.resumeAt
  iintro ⟨_,Hc,Hclk,Hp,HT,Ht,Htrap,HF,HΦ⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists t
  iframe Ht Htrap HF
  ipureintro
  exact ⟨q,prior,by rw [ite_eq_right all]; exact reached⟩

end M0.Runtime.Input
