import M0.Runtime.Geometry.Dispatch
import M0.Runtime.Allocation.Logger
import M0.Runtime.Allocation.Source

/-! Compose the allocator and logger calls. The incoming memory needs
only the pre-existing boot words and the writable maximum-level cell.
The two calls establish all fields needed by the AP setup proof. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Selection
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize M0.Rust.PostFdt
open M0.Runtime.Report M0.Runtime.Allocation

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

structure BeforeLog (b : BootConfig) (s : State) : Prop where
  sp : s.regs.get 2 = KernelInit.linked.second
  gp : bootGP s.regs
  source : Source b s.mem
  base : Word s.mem globalPA 8 (Rust.linearVA b.dtb)
  len : Word s.mem (globalPA+8) 8 b.blobBytes
  tree : Word s.mem oncePA 4 2
  isa : Word s.mem (KA.highPA KA.isaExtensions + 16) 4 2
  serial : Word s.mem Rust.serialPA 4 2
  custom : Word s.mem (Logger.logPA+24) 1 0
  sample : Word s.mem Log.lookup 1 5
  state : Word s.mem Logger.statePA 8 0
  max : Has s.mem Logger.maxPA 8
  ptr : Word s.mem storages 8 0
  length : Word s.mem (storages+8) 8 0
  empty : Word s.mem flag 4 0
  offset : Word s.mem (wordAt sourcePA 131) 8 0xffffffff00000000
  mode : Word s.mem (wordAt sourcePA 134) 8 8
  id : Word s.mem current 4 0

structure AfterLog (b : BootConfig) (s : State) : Prop where
  sp : s.regs.get 2 = KernelInit.linked.second
  gp : bootGP s.regs
  s18 : s.regs.get 18 = KA.earlyInfo
  a0 : s.regs.get 10 = 0
  space : Space b s.mem
  contents : Contents b s.mem
  regions : Report.Regions b s.mem
  fixed : Fixed b s.mem

private theorem regions {b : BootConfig} {m : Memory} (h : Report.Regions b m) :
    Report.Regions b (Log.initialized m) := by
  have all : ∀ i : Fin 6, let a := Report.info + 0x38 + BitVec.ofNat 64 (24 * i.val)
      Log.Away a 8 ∧ Log.Away (a+8) 8 ∧ Log.Away (a+16) 1 := by decide +kernel
  refine ⟨Log.keep h.1 (by decide +kernel),fun i => ?_⟩
  obtain ⟨start,size,tag⟩ := h.2 i
  obtain ⟨a,c,d⟩ := all i
  exact ⟨Log.keep start a,Log.keep size c,Log.keep tag d⟩

private theorem contents {b : BootConfig} {m : Memory} (h : Contents b m) :
    Contents b (Log.initialized m) := by
  obtain ⟨l,a,b0,t,s,d,c,e,v,n,w,f,k,i⟩ := h
  refine ⟨Log.keep l ?_,Log.keep a ?_,Log.keep b0 ?_,Log.keep t ?_,Log.keep s ?_,Log.keep d ?_,
    Log.keep c ?_,Log.keep e ?_,Log.keep v ?_,Log.keep n ?_,Log.keep w ?_,Log.keep f ?_,
    Log.keep k ?_,Log.keep i ?_⟩
  all_goals decide +kernel

theorem logger {b : BootConfig} {s : State} (p : Plan b allowHigh)
    (prefer : Prefer (layoutFor b)) (h : BeforeLog b s) :
    ∃ t, program.run b.ram Allocator.callPC s (callBlocks b + 8) = some (Logger.retPC,t) ∧ AfterLog b t := by
  obtain ⟨u,left,out⟩ := publish h.source p.layout prefer h.sp h.gp
  obtain ⟨v,mem⟩ := h.max
  have input : Log.Input u.mem :=
    ⟨out.early,out.keep h.sample (by decide +kernel),out.keep h.state (by decide +kernel),
      v,out.keep mem (by decide +kernel)⟩
  have space := h.source.space.transport out.shape
  obtain ⟨q,right,sp,gp,link,zero,space',post⟩ := Log.execute p space input u.regs
  have written := out.contents h.ptr h.length h.empty h.offset h.mode h.id
  refine ⟨_,transfer left right,sp.trans out.sp,gp.trans out.gp,link,zero,space',contents written,
    regions out.regions,?_⟩
  refine ⟨Log.keep (out.keep h.base ?_) ?_,Log.keep (out.keep h.len ?_) ?_,
    Log.keep (out.keep h.tree ?_) ?_,Log.keep out.early ?_,Log.keep (out.keep h.isa ?_) ?_,
    post.state,Log.keep (out.keep h.serial ?_) ?_,post.level,Log.keep (out.keep h.custom ?_) ?_⟩
  all_goals decide +kernel

end M0.Runtime.Geometry.Selection
