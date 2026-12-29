import M0.Runtime.Allocation.CountExit
import M0.Runtime.Geometry.Logger

/-! The caller's data and saved registers survive all writes below the
count_processors save area. The stack and global data need not share a
single span. This connects the allocator/logger and AP/metadata proofs
to the two ends of the processor traversal. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize M0.Runtime.Report M0.Runtime.Geometry

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

structure Globals (b : BootConfig) (m : Memory) : Prop where
  space : Space b m
  contents : Contents b m
  regions : Report.Regions b m
  fixed : Fixed b m

structure Held (b : BootConfig) (m : Memory) : Prop extends Globals b m where
  slots : ∃ old, Restores (pushed old) m

structure AtCpus (b : BootConfig) (t : State) : Prop where
  stack : t.regs.get 2 = sp
  gp : bootGP t.regs
  link : t.regs.get 1 = (rv_pc% KA.processorCount [25])
  src : t.regs.get 8 = sp + 0x40
  out : t.regs.get 10 = sp + 8
  tree : t.regs.get 11 = KA.deviceTree
  data : Held b t.mem

def Protected (m t : Memory) :=
  ∀ {a n v}, Word m a n v → base.toNat ≤ a.toNat → Word t a n v

variable {b : BootConfig} {m t : Memory} {r : RegMap} {s : State}

theorem Globals.keep (h : Globals b m) (shape : t.map View.area = m.map View.area)
    (pres : ∀ {a n v}, Word m a n v → base.toNat + 104 ≤ a.toNat → Word t a n v) :
    Globals b t := by
  refine ⟨h.space.transport shape,?_,?_,?_⟩
  · obtain ⟨l,a,b0,t,s,d,c,e,v,n,w,f,k,i⟩ := h.contents
    refine ⟨pres l ?_,pres a ?_,pres b0 ?_,pres t ?_,pres s ?_,pres d ?_,pres c ?_,
      pres e ?_,pres v ?_,pres n ?_,pres w ?_,pres f ?_,pres k ?_,pres i ?_⟩
    all_goals decide +kernel
  · have all : ∀ i : Fin 6, let a := Report.info + 0x38 + BitVec.ofNat 64 (24 * i.val)
        base.toNat + 104 ≤ a.toNat ∧ base.toNat + 104 ≤ (a+8).toNat ∧
          base.toNat + 104 ≤ (a+16).toNat := by decide +kernel
    refine ⟨pres h.regions.1 (by decide +kernel),fun i => ?_⟩
    obtain ⟨start,size,tag⟩ := h.regions.2 i
    obtain ⟨a,c,d⟩ := all i
    exact ⟨pres start a,pres size c,pres tag d⟩
  obtain ⟨a,d,e,f,g,j,k,l,u⟩ := h.fixed
  refine ⟨pres a ?_,pres d ?_,pres e ?_,pres f ?_,pres g ?_,pres j ?_,pres k ?_,pres l ?_,pres u ?_⟩
  all_goals decide +kernel

theorem Held.keep (h : Held b m) (shape : t.map View.area = m.map View.area)
    (pres : Protected m t) : Held b t := by
  obtain ⟨old,slots⟩ := h.slots
  refine ⟨h.toGlobals.keep shape ?_,old,fun c hc => pres (slots c hc) (validSaved c hc).2.1⟩
  intro a n v hv lo
  apply pres hv
  omega

theorem afterLog {allowHigh : Bool} (p : Plan b allowHigh) (h : Selection.AfterLog b s) :
    ∃ out, program.run b.ram Logger.retPC s 3 = some (KA.cpus,out) ∧ AtCpus b out := by
  obtain ⟨t,run,w,held,_⟩ := start p h.space h.sp h.fixed.tree
  have globals : Globals b s.mem := ⟨h.space,h.contents,h.regions,h.fixed⟩
  exact ⟨_,run,rfl,h.gp,rfl,rfl,rfl,rfl,globals.keep (runShape run) (fun v lo => w.keep v (Or.inl lo)),s.regs,held⟩

theorem fromSelection {allowHigh : Bool} (p : Plan b allowHigh) (prefer : Prefer (layoutFor b))
    (h : Selection.BeforeLog b s) :
    ∃ out, program.run b.ram Allocator.callPC s (Selection.toCpus b) = some (KA.cpus,out) ∧ AtCpus b out := by
  obtain ⟨t,left,mid⟩ := Selection.logger p prefer h
  obtain ⟨u,right,final⟩ := afterLog p mid
  exact ⟨u,transfer left right,final⟩

theorem fromCount (p : Plan b) (bound : metaStart b ≤ linearLimit)
    (hs : s.regs.get 2 = sp) (gp : bootGP s.regs)
    (n : BitVec.extractLsb' 0 32 (s.regs.get 8) = harts b) (h : Held b s.mem) :
    ∃ out : State, program.run b.ram finish s (2 + (blocks b + 1)) = some (KA.frameMeta,out) ∧
      AtMeta b s.mem out ∧ Metadata.Source b out.mem ∧ Fixed b out.mem := by
  obtain ⟨old,slots⟩ := h.slots
  obtain ⟨out,run,post⟩ := throughMeta p bound hs gp slots n (h.space.before p bound h.contents)
  exact ⟨out,run,post,post.source h.space h.fixed h.regions,post.fixed h.fixed⟩

end M0.Runtime.Allocation.Processors
