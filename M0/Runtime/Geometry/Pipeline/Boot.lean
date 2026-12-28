import M0.Runtime.Geometry.Pipeline.Complete

/-! Specialization to the boot producer. The dynamic sweep computes the
same six records and instruction trace as the layout-specific proof. -/

namespace M0.Runtime.Geometry.Pipeline
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Normalize M0.FrameMeta

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

open M0.Regions
open private M0.Runtime.Geometry.Normalize.seed M0.Runtime.Geometry.Normalize.splitProgram
  from M0.Runtime.Geometry.Merge
open private M0.Runtime.Geometry.Buffers.regs from M0.Runtime.Geometry.Buffers

namespace Boot
variable {l : RegionLayout} {b : BootConfig} {m : Memory} {s : State}

private theorem cuts (v : l.Valid) :
    Search.cuts (BootSweep.input l) =
      [l.ram.base,l.ram.limit,l.kernelStart,l.kernelEnd,l.dtbStart,l.dtbEnd] := by
  have h := v.before
  have k := v.kernel
  have g := v.gap
  have d := v.blob
  have a := v.after
  have t := v.top
  obtain ⟨ha,_,hz⟩ := span_eq (show l.ram.base < l.ram.limit by omega) t 8
  obtain ⟨ka,_,kz⟩ := span_eq k (by omega) 4
  obtain ⟨da,_,dz⟩ := span_eq d (by omega) 5
  simp only [BootSweep.input,Search.cuts,ha,hz,ka,kz,da,dz]

private theorem pending (v : l.Valid) :
    (Search.pending (BootSweep.input l) 0 l.ram.limit).length = 6 := by
  rw [Search.pending,cuts v]
  obtain ⟨a,b,c,d,e,f,_⟩ := v
  simp (disch := omega) [List.eraseDups_cons,List.filter_cons,ite_eq_left]

theorem input (v : l.Valid) : Input (BootSweep.input l) l.ram.limit := by
  have n := pending v
  have c := cuts v
  obtain ⟨a,b,k,d,e,f,t,pa,pb,pc,pd,pe,pf⟩ := v
  refine ⟨by change 3 ≤ 512; decide,?_,by omega,?_,?_,by omega⟩
  · have r := span_eq (show l.ram.base < l.ram.limit by omega) t 8
    have i := span_eq k (by omega) 4
    have j := span_eq e (by omega) 5
    simp only [BootSweep.input,List.forall_mem_cons,r.2.2,i.2.2,j.2.2]
    exact ⟨t,by omega,by omega,by simp⟩
  · rw [c]; simp
  rw [c]
  simp only [List.forall_mem_cons]
  exact ⟨pa,pf,pb,pc,pd,pe,by simp⟩

private theorem sweep (v : l.Valid) :
    Search.plan (BootSweep.input l) l.ram.limit = intervals l := by
  have s (p : BootSweep.Pass) := (BootSweep.shape v p).2
  have x := s .low
  have y := s .first
  have z := s .image
  have u := s .middle
  have w := s .blob
  have q := s .last
  simp only [BootSweep.Pass.begin,BootSweep.Pass.finish] at x y z u w q
  rw [Search.plan,pending v]
  obtain ⟨a,b,c,d,e,f,_⟩ := v
  simp (disch := omega) only [Search.planFrom,x,y,z,u,w,q,ite_eq_left,ite_eq_right]
  rfl

theorem result (v : l.Valid) : Search.result (BootSweep.input l) l.ram.limit = l.regions := by
  rw [Geometry.Normalize.Search.result,Search.emitted,sweep v]
  rfl

theorem sites (v : l.Valid) : Search.sites (BootSweep.input l) l.ram.limit = Merge.program := by
  rw [Search.sites,Search.emitted,sweep v,M0.Runtime.Geometry.Normalize.splitProgram l]
  kernel_rfl

theorem backing (v : (layoutFor b).Valid) :
    Backing (BootSweep.input (layoutFor b)) b.ram.limit b.ram := by
  let l := layoutFor b
  change Backing (BootSweep.input l) l.ram.limit l.ram
  change l.Valid at v
  have low : l.kernelStart < 2^32 := by change KA.linked.physBase.toNat < 2^32; decide +kernel
  obtain ⟨_,h,k,g,d,a,t,_⟩ := v
  have r := span_eq (show l.ram.base < l.ram.limit by omega) t 8
  have i := span_eq k (by omega) 4
  have j := span_eq d (by omega) 5
  constructor
  · simp only [BootSweep.input,List.forall_mem_cons]
    exact ⟨fun _ => ⟨by rw [r.1],by rw [r.2.2]⟩,fun bad => absurd bad (by change (4 : BitVec 8) ≠ 8; decide),
      fun bad => absurd bad (by change (5 : BitVec 8) ≠ 8; decide),by simp⟩
  refine ⟨l.ram.base,by omega,by omega,⟨_,List.mem_cons_self,rfl,?_⟩,?_⟩
  · simp only [Region.contains,r.1,r.2.2]; omega
  simp only [BootSweep.input,List.forall_mem_cons,Region.contains,i.1,j.1]
  exact ⟨fun _ => by change 8 ≤ 8; decide,fun hit => by omega,fun hit => by omega,by simp⟩

theorem aligned (v : (layoutFor b).Valid) (sep : View.separated m) (a : Alignment.Result b m s) :
    Aligned (BootSweep.input (layoutFor b)) b.ram.limit s := by
  refine ⟨?_,M0.Runtime.Geometry.Buffers.regs a.ready,a.limit,a.gp,?_,a.ra⟩
  · unfold View.separated; rw [a.shape]; exact sep
  obtain ⟨ds,has,enc⟩ := a.records
  have rows := BootSweep.table (layoutFor b) ds
  rw [← M0.Runtime.Geometry.Normalize.seed v ds,seedFor_eq _ _ _ _ enc] at rows
  exact ⟨ds,has,rows⟩

/-- Both pool choices and every selection branch coincide with the
existing boot itinerary, including its high-address tie policy. -/
theorem selection (v : l.Valid) (p : Prefer l) :
    Selection.vacant.select (Search.result (BootSweep.input l) l.ram.limit) = Selection.answer l := by
  rw [result v]
  exact (Selection.specialize v p).2

theorem itinerary (v : l.Valid) (p : Prefer l) :
    visits (Search.result (BootSweep.input l) l.ram.limit) = Selection.sites (Selection.route l) := by
  obtain ⟨path,out⟩ := Selection.specialize v p
  have branch : (Selection.answer l).hasHigh = (Selection.route l).hasHigh := by
    have h : (!(Selection.answer l).hasHigh) = !(Selection.route l).hasHigh := Selection.highBranch v p
    simpa only [Bool.not_not] using congrArg Bool.not h
  rw [result v,visits,← path,out,branch]
  rfl

private theorem arenaEq {x y : Pools.Arena} (ram : x.ram = y.ram)
    (a : x.lowBase = y.lowBase) (z : x.lowLimit = y.lowLimit)
    (u : x.highBase = y.highBase) (w : x.highLimit = y.highLimit) : x = y := by
  cases x
  cases y
  simp only at ram a z u w
  subst_vars
  rfl

theorem arena (v : (layoutFor b).Valid) (p : Prefer (layoutFor b)) :
    ((input v).backed (backing v)).arena = Pools.Arena.ofBoot b := by
  have eq := selection v p
  exact arenaEq rfl (congrArg Selection.Winners.a eq) (congrArg Selection.Winners.z eq)
    (congrArg Selection.Winners.u eq) (congrArg Selection.Winners.w eq)

theorem fields {n : Nat} {t : State} (v : (layoutFor b).Valid) (p : Prefer (layoutFor b))
    (run : FullTrace b (BootSweep.input (layoutFor b)) b.ram.limit n s t) :
    Allocation.Fields b t.mem (Allocation.table b) := by
  obtain ⟨_,_,_,_,_,_,_,_,out⟩ := run.stages
  have f := out.fields ((input v).backed (backing v))
  change Allocation.Fields ((input v).backed (backing v)).arena t.mem
    ((input v).backed (backing v)).arena.lowBase at f
  rw [arena v p] at f
  exact f

end Boot
end M0.Runtime.Geometry.Pipeline
