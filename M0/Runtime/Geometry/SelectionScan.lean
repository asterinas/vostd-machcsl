import M0.Runtime.Geometry.Selection.Setup

/-! Instantiate selection with the producer's six records. Only the
outcome and the linked itinerary depend on this particular layout. -/
namespace M0.Runtime.Geometry.Selection
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Conditions M0.Allocator.Sites
open M0.FrameMeta.Extrema (Row Rows limit cursor)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

private theorem itinerary {l : RegionLayout} (v : l.Valid) (p : Prefer l) :
    let q := route l
    side q.mid l.kernelEnd l.dtbStart ∧ side q.tail l.dtbEnd l.ram.limit ∧
    decide (2^32 < l.dtbStart) = q.takeMid ∧
    decide (Pools.middleBytes l < Pools.lastBytes l) = q.takeLast ∧
    decide (2^32 < l.ram.limit) = q.hasHigh := by
  have h := p.1
  have b := v.blob
  have a := v.after
  dsimp only [route]
  unfold Pools.middleBytes Pools.lastBytes Pools.lastBase
  repeat' split
  all_goals simp only [Route.mid,Route.tail,Route.takeMid,Route.takeLast,Route.hasHigh,
      side,decide_eq_true_eq,decide_eq_false_iff_not]; omega


private def first (l : RegionLayout) := span l.ram.base l.kernelStart 8
private def last (l : RegionLayout) := span l.dtbEnd l.ram.limit 8
private def left (l : RegionLayout) := vacant.step (first l)
private def middle (l : RegionLayout) := (left l).step l.main

def answer (l : RegionLayout) : Winners :=
  ⟨l.main.start,Pools.lowEnd l,Pools.highStart l,Pools.highEnd l⟩

private theorem lengths {l : RegionLayout} (v : l.Valid) (p : Prefer l) :
    let q := route l
    classify (first l) = .below ∧ vacant.keep (first l) = false ∧ vacant.take (first l) = false ∧
    classify l.main = q.mid ∧ (left l).keep l.main = false ∧ (left l).take l.main = q.takeMid ∧
    classify (last l) = q.tail ∧ (middle l).keep (last l) = true ∧
    (middle l).take (last l) = q.takeLast := by
  obtain ⟨mid,tail,takeM,takeL,_⟩ := itinerary v p
  have ha := v.before
  have hb := v.kernel
  have hc := v.gap
  have hd := v.blob
  have he := v.after
  have ht := v.top
  have hlo := p.1
  have f := span_eq ha (show l.kernelStart < 2^64 by omega) 8
  have g := span_eq he ht 8
  have hm := v.mainSize
  have Z : vacant.low = 0 ∧ vacant.high = 0 := by decide
  have vf : SoundRow (first l) := by unfold SoundRow first; omega
  have vm : SoundRow l.main := by unfold SoundRow; omega
  have vg : SoundRow (last l) := by unfold SoundRow last; omega
  have prior := Winners.step_result (s := vacant) ⟨Nat.le_refl _,Nat.le_refl _⟩ vf
  have thenMid := Winners.step_result prior.1 vm
  have lf : (left l).low = l.kernelStart - l.ram.base ∧ (left l).high = 0 := by
    rw [left,prior.2.1,prior.2.2,ite_eq_left (show (first l).tag = 8 from rfl),
      ite_eq_left (show (first l).tag = 8 from rfl),Z.1,Z.2]
    unfold lowBytes highBytes first
    omega
  have lm : (middle l).low = min l.dtbStart (2^32) - l.kernelEnd ∧
      (middle l).high = Pools.middleBytes l := by
    have ml : (middle l).low = max (left l).low (lowBytes l.main) :=
      thenMid.2.1.trans (ite_eq_left (show l.main.tag = 8 from rfl))
    have mh : (middle l).high = max (left l).high (highBytes l.main) :=
      thenMid.2.2.trans (ite_eq_left (show l.main.tag = 8 from rfl))
    rw [ml,mh,lf.1,lf.2]
    have := p.2.1
    unfold lowBytes highBytes Pools.middleBytes
    omega
  refine ⟨classify_eq ?_ vf,?_,?_,classify_eq ?_ vm,?_,?_,classify_eq ?_ vg,?_,?_⟩
  · unfold first
    change (span l.ram.base l.kernelStart 8).stop < 2^32
    omega
  · rw [Winners.keep,Z.1,decide_eq_false_iff_not]
    unfold lowBytes first
    omega
  · rw [Winners.take,Z.2,decide_eq_false_iff_not]
    unfold highBytes first
    omega
  · rwa [hm.1,hm.2.2]
  · rw [Winners.keep,lf.1,decide_eq_false_iff_not,lowBytes,hm.1,hm.2.2]
    exact Nat.not_le_of_gt p.2.1
  · rw [Winners.take,lf.2,highBytes,hm.1,hm.2.2,← takeM,decide_eq_decide]
    omega
  · unfold last
    rwa [g.1,g.2.2]
  · rw [Winners.keep,lm.1,decide_eq_true_eq,lowBytes,last,g.1,g.2.2]
    exact p.2.2
  · rw [Winners.take,lm.2,highBytes,last,g.1,g.2.2]
    exact takeL

private theorem result {l : RegionLayout} (v : l.Valid) (p : Prefer l) :
    (middle l).step (last l) = answer l := by
  obtain ⟨_,fk,ft,_,mk,mt,_,lk,lt⟩ := lengths v p
  obtain ⟨_,_,takeM,takeL,_⟩ := itinerary v p
  have hg := span_eq v.after v.top 8
  have leftEq : left l = vacant.replace (first l) false false := by
    rw [left,Winners.step,ite_eq_left (show (first l).tag = 8 from rfl),fk,ft]
  have midEq : middle l = (left l).replace l.main false (decide (2^32 < l.dtbStart)) := by
    rw [middle,Winners.step,ite_eq_left (show l.main.tag = 8 from rfl),mk,mt,takeM]
  rw [Winners.step,ite_eq_left (show (last l).tag = 8 from rfl),lk,lt,← takeL,midEq,leftEq]
  simp only [answer,Winners.replace,decide_eq_true_eq,Bool.false_eq_true,ite_false,ite_true,
    last,hg.1,hg.2.2,v.mainSize.1,v.mainSize.2.2,
    Nat.max_eq_right (Nat.le_of_lt p.1),Pools.lowEnd,Pools.highStart,Pools.highEnd,Pools.lastBase,
    apply_ite (BitVec.ofNat 64)]
  rfl

private def row (v : List Site) (rest : List Site) := allocatorInit_at63 ++ (v ++ (allocatorInit_at61 ++ rest))

private theorem plan (q : Route) :
    (scan q).flatten = pre ++ row [] (row (visit .below true false).flatten
      (row [] (row (visit q.mid true q.takeMid).flatten
        (row [] (row (visit q.tail false q.takeLast).flatten []))))) := by
  cases q <;> kernel_rfl

theorem specialize {l : RegionLayout} (v : l.Valid) (p : Prefer l) :
    (scan (route l)).flatten = pre ++ trace vacant l.regions ∧
    vacant.select l.regions = answer l := by
  let a := span 0 l.ram.base 1
  let b := span l.kernelStart l.kernelEnd 4
  let c := span l.dtbStart l.dtbEnd 5
  have ignore (w : Winners) (x : Region) (h : x.tag ≠ 8) :
      visitBody x w = [] ∧ w.step x = w := by
    rw [visitBody,ite_eq_right h,Winners.step,ite_eq_right h]
    exact ⟨rfl,rfl⟩
  have ia := ignore vacant a (by change (1 : BitVec 8) ≠ 8; decide)
  have ib := ignore (left l) b (by change (4 : BitVec 8) ≠ 8; decide)
  have ic := ignore (middle l) c (by change (5 : BitVec 8) ≠ 8; decide)
  obtain ⟨f,fk,ft,g,mk,mt,y,lk,lt⟩ := lengths v p
  have bf : visitBody (first l) vacant = (visit .below true false).flatten := by
    rw [visitBody,ite_eq_left (show (first l).tag = 8 from rfl),f,fk,ft]; rfl
  have bm : visitBody l.main (left l) = (visit (route l).mid true (route l).takeMid).flatten := by
    rw [visitBody,ite_eq_left (show l.main.tag = 8 from rfl),g,mk,mt]; rfl
  have bl : visitBody (last l) (middle l) = (visit (route l).tail false (route l).takeLast).flatten := by
    rw [visitBody,ite_eq_left (show (last l).tag = 8 from rfl),y,lk,lt]; rfl
  have eq : l.regions = [a,first l,b,l.main,c,last l] := rfl
  rw [eq,plan]
  have h1 : vacant.step (first l) = left l := rfl
  have h2 : (left l).step l.main = middle l := rfl
  simp only [trace,row,Winners.select,List.foldl_cons,List.foldl_nil,ia.1,ia.2,ib.1,ib.2,
    ic.1,ic.2,h1,h2,bf,bm,bl,result v p,and_self]

theorem highBranch {l : RegionLayout} (v : l.Valid) (p : Prefer l) :
    bcond .BGEU (Pools.highStart l) (Pools.highEnd l) = !(route l).hasHigh := by
  obtain ⟨_,_,_,_,high⟩ := itinerary v p
  rw [bcond,← high]
  apply congrArg Bool.not
  have h := v.blob
  have t := v.top
  have e := v.after
  rw [Bool.eq_iff_iff,BitVec.ult_iff_toNat_lt,decide_eq_true_eq]
  unfold Pools.highStart Pools.highEnd Pools.middleBytes Pools.lastBytes Pools.lastBase
  repeat' split
  all_goals simp only [BitVec.toNat_ofNat]; omega

end M0.Runtime.Geometry.Selection
