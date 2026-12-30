import M0.Runtime.Kspace.Refill.Receipt
import M0.Runtime.Kspace.Refill.Windows
import M0.Runtime.Kspace.Pool.Choose.FromMiss
import M0.Runtime.Kspace.Refill.FreeLists
import M0.Runtime.Kspace.Table.Dispatch.Link

/-! Link the page-table batch to both allocation outcomes, the
balancing decision and any mandatory out-of-range descent. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Format Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

def execution := ((Console.refillCode ++ Pool.Success.rows) ++ Pool.Balance.rows) ++
  Pool.Transfer.descentRows

theorem executionRows : execution ⊆ Console.program.rows :=
  List.append_subset.mpr ⟨List.append_subset.mpr
    ⟨List.append_subset.mpr ⟨rows,successRows⟩,balanceRows⟩,descentRows⟩

def tailCode := returning ++ Table.Dispatch.rows
def fullCode := execution ++ tailCode

theorem fullRows : fullCode ⊆ Console.program.rows :=
  List.append_subset.mpr ⟨executionRows,List.append_subset.mpr
    ⟨List.append_subset.mpr ⟨transferRows,List.append_subset.mpr ⟨exitRows,cacheRows⟩⟩,
      (List.append_subset.mp tableRows).1⟩⟩

def target (b : BootConfig) :=
  if recursive b then balanceTarget b else Table.Dispatch.exitPC (success b)

def Outcome (b : BootConfig) (u t : State) :=
  if recursive b then t = u else
    ∃ v y, Returned b u v y (freeBefore b) ∧ FreeLists b v y ∧ Table.Dispatch.Post v t (success b)

def Complete (img : Image) (b : BootConfig) (s t : State) :=
  ∃ u, Result img b s u ∧ Outcome b u t

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {s x : State} {img : Image}

theorem run (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (src : Source img b s) (image : ImageOK img) (miss : Kspace.Post img s x) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Pool.exitPC (x.own cpu)
      execution (balanceTarget b) (t.own cpu) ∧ Result img b s t := by
  obtain ⟨u,z,first,locked,⟨r,choice,saved,pick⟩⟩ := Pool.Choose.fromMiss (rsw := rsw) cpu hc
    bank p cov ram (ready p src.stock miss) miss.ready.2.2.1
  have search : Post img b s u := ⟨x,miss,locked⟩
  obtain ⟨_,supply⟩ := src.supply
  have stack := (saved 2 (by decide)).trans miss.ready.1
  have ready := Pool.Serve.ready p supply cov choice stack search.framed
    (search.published p src.published) (search.track src) (search.dispatch image) pick
  obtain ⟨v,second,done⟩ := Pool.Serve.run (rsw := rsw) cpu hc bank p cov ram ready
  have issue : Issued img b s u v := ⟨x,z,r,miss,locked,saved,ready,done⟩
  have access := Tree.access cpu hc b rsw
  obtain ⟨w,third,balanced⟩ := Pool.Balance.run cpu hc bank access (issue.balance p src image)
  rw [issue.target] at third
  obtain ⟨t,last,progress⟩ := descend cpu hc bank access issue balanced
  exact ⟨t,((first.append second).append third).append last,⟨image,u,v,w,issue,balanced,progress⟩⟩

/-- For a wrapped order we expose the bounded descent. Otherwise the
allocator actually returns, including when no block could be granted.
The lock's subword footprint follows from ownership at this checkpoint. -/
theorem resume (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (src : Source img b s) {u : State} (h : Result img b s u) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (balanceTarget b) (u.own cpu)
      tailCode (target b) iprop(∃ t : State, ⌜Complete img b s t⌝ ∗ t.own cpu) := by
  intro image ok
  unfold Binary.resumeAt State.own tailCode
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨Hr,Hm⟩,HΦ⟩
  by_cases active : recursive b
  · rw [target,ite_eq_left active]
    iapply HΦ $$ Hc Hclk Hp HT
    iexists u
    iframe Hr Hm
    ipureintro
    exact ⟨u,h,by rw [Outcome,ite_eq_left active]⟩
  have locked := (h.receipt p src).locked
  ihave %full := Segment.whole locked (by decide) $$ Hm
  obtain ⟨v,path,y,out⟩ := finish (rsw := rsw) cpu hc bank p cov ram src h active full
  obtain ⟨t,last,dispatch⟩ := Table.Dispatch.path cpu hc bank (Tree.access cpu hc b rsw)
    (hit := success b) (Table.Dispatch.ready out).1
  have step := path.append last image ok
  unfold Binary.resumeAt State.own at step
  rw [target,ite_eq_right active]
  iapply step
  iframe Hw Hc Hclk Hp HT Hr Hm
  iintro Hc Hclk Hp HT Ht
  iapply HΦ $$ Hc Hclk Hp HT
  iexists t
  iframe Ht
  ipureintro
  refine ⟨u,h,?_⟩
  rw [Outcome,ite_eq_right active]
  exact ⟨v,y,out,out.freeLists p (src.exactCurrent p cov),dispatch⟩

theorem complete (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (src : Source img b s) (image : ImageOK img) (miss : Kspace.Post img s x) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Pool.exitPC (x.own cpu)
      fullCode (target b) iprop(∃ t : State, ⌜Complete img b s t⌝ ∗ t.own cpu) := by
  obtain ⟨_,path,h⟩ := run (rsw := rsw) cpu hc bank p cov ram src image miss
  exact path.append (resume cpu hc bank p cov ram src h)

end M0.Runtime.Kspace.Refill
