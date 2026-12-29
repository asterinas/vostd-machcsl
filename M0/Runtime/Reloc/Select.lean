import M0.DeviceTree.Memory.RegionBoot
import M0.Runtime.Allocation.CountDescriptor

/-! The allocator, logger and count_processors prologue leave the DTB,
the global descriptor and the read-only image unchanged. Reconstruct
the stack view needed by the processor traversal at the new PC. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Select
open View Geometry Allocation Allocation.Processors M0.Rust.PostFdt

variable {m t rest : Memory} {img : Image} {dt : File} {pa : PAddr} {b : BootConfig}
    {st : Bytes} {s : State} {r : RegMap}

abbrev mem (st : Bytes) (pa : PAddr) (dt : File) (img : Image) (rest : Memory) :=
  Node.Cpus.memory st (Node.blob pa dt :: Snapshot.data pa dt img rest)

private theorem split {xs : List Interval} {q : Interval}
    (eq : t.map area = q :: xs) : ∃ d tail, t = d :: tail ∧ area d = q ∧ tail.map area = xs := by
  cases t with
  | nil => contradiction
  | cons s ss =>
    exact ⟨s,ss,rfl,List.cons.inj eq⟩

theorem reverse (h : simulation.rel m t) (shape : m.map area = t.map area) :
    simulation.rel t m := by
  obtain ⟨a,c,_,f,hm,ht⟩ := h
  exact ⟨c,a,fun q hq => ⟨q,by rw [shape]; exact hq,Nat.le_refl _,Nat.le_refl _⟩,f,ht,hm⟩

theorem canonical (sep' : View.separated m)
    (layout : m.map area = (mem st pa dt img rest).map area)
    (blob : hasSpan m (Node.blob pa dt))
    (ro : hasSpan m ⟨initRoPA,initRoSize,roBytes img⟩)
    (desc : hasSpan m ⟨globalPA,56,Find.raw pa dt⟩) :
    ∃ u tail, (mem u pa dt img tail).map area = m.map area ∧
      simulation.rel (mem u pa dt img tail) m := by
  have eq := layout
  simp only [mem,Node.Cpus.memory,Snapshot.data,List.map_cons] at eq
  obtain ⟨⟨a,j,u⟩,xs,e0,l0,h0⟩ := split eq
  obtain ⟨d,ys,e1,_,h1⟩ := split h0
  obtain ⟨z,zs,e2,_,h2⟩ := split h1
  obtain ⟨g,tail,e3,_,h3⟩ := split h2
  obtain ⟨ha,hj⟩ := Interval.mk.inj l0
  have ha' : a = initStackPA := BitVec.eq_of_toNat_eq ha
  change j = initStackSize at hj
  subst a j
  have shape : (mem u pa dt img tail).map area = m.map area := by
    rw [layout]
    simp only [mem,Node.Cpus.memory,Snapshot.data,List.map_cons,h3,area]
  have sub : Submem (mem u pa dt img tail) m := by
    intro v hv
    simp only [mem,Node.Cpus.memory,Snapshot.data,List.mem_cons] at hv
    rcases hv with rfl|rfl|rfl|rfl|hv
    · exact ⟨_,by rw [e0]; exact List.mem_cons_self,Subspan.refl _⟩
    · exact blob
    · exact ro
    · exact desc
    exact ⟨_,by rw [e0,e1,e2,e3]; simp [hv],Subspan.refl _⟩
  have rel := View.relate (by unfold View.separated; rw [shape]; exact sep') sep' sub
  exact ⟨u,tail,shape,rel⟩

theorem rebuild (h : AtCpus b s) (post : Preserved (mem st pa dt img rest) s.mem)
    (sep : View.separated (mem st pa dt img rest))
    (hi : Input.Tail.apPA.toNat ≤ pa.toNat) :
    ∃ u tail, AtCpus b ⟨s.regs,mem u pa dt img tail⟩ ∧
      simulation.rel (mem u pa dt img tail) s.mem := by
  have blob := Discover.asSpan (s := Node.blob pa dt) (post.high
    (Discover.asWord sep ⟨_,List.mem_of_getElem? (i := 1) rfl,Subspan.refl _⟩) hi)
  have ro := Discover.asSpan (s := ⟨initRoPA,initRoSize,roBytes img⟩) (post.keep
    (Discover.asWord sep ⟨_,List.mem_of_getElem? (i := 2) rfl,Subspan.refl _⟩)
    (show Selection.Stable initRoPA initRoSize by decide +kernel)
    (show Log.Away initRoPA initRoSize by decide +kernel)
    (show Processors.base.toNat+104 ≤ initRoPA.toNat by decide +kernel))
  have desc := Discover.asSpan (s := ⟨globalPA,56,Find.raw pa dt⟩) (post.keep
    (Discover.asWord sep ⟨_,List.mem_of_getElem? (i := 3) rfl,Subspan.refl _⟩)
    (show Selection.Stable globalPA 56 by decide +kernel)
    (show Log.Away globalPA 56 by decide +kernel)
    (show Processors.base.toNat+104 ≤ globalPA.toNat by decide +kernel))
  obtain ⟨u,tail,shape,rel⟩ := canonical h.data.space.sep post.shape blob ro desc
  have held := h.data.keep shape (fun word _ => simulation.word (reverse rel shape) word)
  exact ⟨u,tail,⟨h.stack,h.gp,h.link,h.src,h.out,h.tree,held⟩,rel⟩

/-- Before the allocator runs, check the independent global inputs and
the six published records. The lock is still free, the allocator payload
is unspecified and no saved processor-count frame exists yet. -/
def Inputs (b : BootConfig) (r : RegMap) (m : Memory) : Prop :=
  r.get 2 = KernelInit.linked.second ∧ bootGP r ∧
  Report.Word m Report.alloc 4 0 ∧ Report.Word m earlyPA 4 2 ∧ Report.Word m Logger.logPA 1 0 ∧
  Report.Regions b m ∧
  Report.Word m globalPA 8 (Rust.linearVA b.dtb) ∧
  Report.Word m (globalPA+8) 8 b.blobBytes ∧ Report.Word m oncePA 4 2 ∧
  Report.Word m (KA.highPA KA.isaExtensions + 16) 4 2 ∧ Report.Word m Rust.serialPA 4 2 ∧
  Report.Word m (Logger.logPA+24) 1 0 ∧ Report.Word m Log.lookup 1 5 ∧
  Report.Word m Logger.statePA 8 0 ∧
  Report.Word m Logger.maxPA 8 (((Early.access Logger.maxPA 8 none m).map Prod.fst).getD 0) ∧
  Report.Word m Report.storages 8 0 ∧ Report.Word m (Report.storages+8) 8 0 ∧ Report.Word m flag 4 0 ∧
  Report.Word m (wordAt sourcePA apHartWord) 8 0xffffffff00000000 ∧
  Report.Word m (wordAt sourcePA flushWord) 8 8 ∧ Report.Word m current 4 0 ∧
  Report.Word m (KA.highPA KA.cmdOnce) 4 0

instance (b : BootConfig) (r : RegMap) (m : Memory) : Decidable (Inputs b r m) := by
  unfold Inputs bootGP
  infer_instance

theorem beforeLog (h : Inputs b r m) (space : Space b m) : Selection.BeforeLog b ⟨r,m⟩ := by
  obtain ⟨sp,gp,lock,early,level,regions,base,len,tree,isa,serial,custom,sample,state,max,
    ptr,length,empty,offset,mode,id,cmd⟩ := h
  exact ⟨sp,gp,⟨space,lock,early,level,regions⟩,base,len,tree,isa,serial,custom,sample,state,
    ⟨_,max⟩,ptr,length,empty,offset,mode,id,cmd⟩

def Reached (start : PAddr) (pa : PAddr) (dt : File) (img : Image) (b : BootConfig)
    (s : State) (n : Nat) : Prop :=
  ∃ t r st rest, program.run b.ram start s n = some (Allocator.callPC,t) ∧
    Selection.BeforeLog b ⟨r,mem st pa dt img rest⟩ ∧
    simulation.holds ⟨r,mem st pa dt img rest⟩ t

def search (start : PAddr) (pa : PAddr) (dt : File) (img : Image) (b : BootConfig)
    (s : State) (budget : Nat) : Option Nat := do
  let hit ← Coverage.search program b.ram start Allocator.callPC s budget
  let (st,rest) ← Snapshot.recover pa dt img hit.state.mem
  if Inputs b hit.state.regs (mem st pa dt img rest) then some hit.blocks else none

variable {start : PAddr} {n k budget : Nat} {u : State}

theorem found (space : Space b s.mem) (h : search start pa dt img b s budget = some n) :
    Reached start pa dt img b s n := by
  obtain ⟨hit,run,more⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨st,rest⟩,recovered,last⟩ := Option.bind_eq_some_iff.mp more
  dsimp only at last
  split at last
  case isFalse => contradiction
  rename_i ok
  obtain rfl := Option.some.inj last
  have trace : program.run b.ram start s hit.blocks = some (Allocator.callPC,hit.state) := by
    rw [← Coverage.run_eq,(Coverage.search_sound run).2]; rfl
  have sp := space.transport (runShape trace)
  obtain ⟨shape,rel⟩ := Snapshot.recover_ok sp.sep recovered
  exact ⟨_,hit.state.regs,st,rest,trace,beforeLog ok (sp.transport shape),rfl,rel⟩

theorem cpus (p : Plan b allowHigh) (h : Suitable b allowHigh)
    (hi : Input.Tail.apPA.toNat ≤ pa.toNat) (entry : Reached start pa dt img b s n) :
    Snapshot.ReachedFrom start pa dt img b s (n+Geometry.Selection.toCpus b) := by
  obtain ⟨t,r,st,rest,run,ready,rel⟩ := entry
  obtain ⟨v,localRun,done,kept⟩ := fromSelectionKeep p h.prefer ready
  obtain ⟨w,last,out⟩ := simulation.run rel localRun
  obtain ⟨xs,tail,post,view⟩ := rebuild done kept ready.source.space.sep hi
  have composed : simulation.rel (mem xs pa dt img tail) w.mem := by
    refine View.relate view.1 out.2.2.1 ?_
    intro d hd
    exact Discover.liftSpan out.2 (Discover.liftSpan view ⟨d,hd,Subspan.refl _⟩)
  exact ⟨w,v.regs,xs,Snapshot.data pa dt img tail,Replay.Program.chain run last,
    ⟨tail,rfl⟩,post,out.1,composed⟩

theorem splitAt (first : program.run b.ram KA.nodeFind s k = some (KA.extensionInit,u)) :
    Reached KA.nodeFind pa dt img b s (k+n) ↔ Reached KA.extensionInit pa dt img b u n := by
  unfold Reached
  simp only [Replay.Program.run_add,first,Option.bind_some]

end Select

end M0.Runtime.Reloc
