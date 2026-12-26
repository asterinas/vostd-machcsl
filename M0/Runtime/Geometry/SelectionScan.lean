import M0.Runtime.Geometry.SelectionPath

/-! Compute branch obligations against the actual decoded scan. The
checks model both unsigned subtractions and the saturating range lengths
used by Rust. All register and memory outputs are checked at the join. -/

namespace M0.Runtime.Geometry.Selection
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

private def pick (pc : Addr) : Bool :=
  [0xc4,0xca,0xd0,0xe6,0xf6,0xfa,0x11c].contains (pc - KA.allocatorInit).toNat

private def mv (x : Addr) := applyWord (· + ·) 0 x
private def upper (x : Addr) := withWord x (fun y => y >>> 32)
private def start (x : Region) := pack x.start
private def stop (x : Region) := applyWord (· + ·) (pack x.size) (start x)

private def best (a z : Addr) : Addr :=
  let len := applyWord (· - ·) z a
  let borrow := if z.ult len then (1 : Addr) else 0
  let mask := applyWord (· + ·) borrow 0xffffffffffffffff
  applyWord (· &&& ·) mask len

private def low (l : RegionLayout) := span l.ram.base l.kernelStart 8
private def high (l : RegionLayout) := span l.dtbEnd l.ram.limit 8

private def cut : Addr := 0x100000000

private def lowStop (k : Side) (x : Region) : Addr :=
  match k with
  | .below => mv (stop x)
  | _ => cut

private def highBase (k : Side) (x : Region) : Addr :=
  match k with
  | .above => start x
  | _ => cut

private def lower (k : Side) (x : Region) (a z : Addr) (keep : Bool) (rest : Prop) : Prop :=
  bcond .BNE (upper (start x)) 0 = false ∧
  bcond .BLTU (stop x) cut = (match k with | .below => true | _ => false) ∧
  bcond .BGEU (start x) (stop x) = false ∧
  bcond .BGEU (best a z) (applyWord (· - ·) (lowStop k x) (start x)) = keep ∧ rest

private def higher (k : Side) (x : Region) (a z : Addr) (take : Bool) (rest : Prop) : Prop :=
  bcond .BEQ (upper (stop x)) 0 = false ∧
  bcond .BLTU cut (start x) = (match k with | .above => true | _ => false) ∧
  bcond .BGEU (best a z) (best (highBase k x) (stop x)) = !take ∧ rest

private def round (k : Side) (x : Region) (a z u w : Addr) (keep take : Bool) (rest : Prop) : Prop :=
  match k with
  | .below => lower k x a z keep (bcond .BEQ (upper (stop x)) 0 = true ∧ rest)
  | .crossing => lower k x a z keep (higher k x u w take rest)
  | .atCut | .above => bcond .BNE (upper (start x)) 0 = true ∧ higher k x u w take rest

def readyMem (m rest : Memory) : Prop :=
  match m with
  | a :: f :: d :: tail =>
    if checkWord a.base (phys Allocator.sp) && a.len == 0xa0 &&
       checkWord f.base Allocator.lockPA && f.len == 4 &&
       checkWord d.base (Allocator.lockPA + 8) && d.len == 56 &&
       checkWord (read a.bytes 0x98 8) Allocator.retPC &&
       (List.range 4).all (fun i => f.bytes i == Publish.bytes 1 i)
    then tail = rest else False
  | _ => False

def ready (l : RegionLayout) (vs : Bytes) (s : Early.State) : Prop :=
  s.regs.get 2 = Allocator.sp ∧ s.regs.get 8 = KA.allocator ∧ s.regs.get 9 = Pools.highStart l ∧
  s.regs.get 10 = Pools.highEnd l ∧ s.regs.get 12 = Pools.highStart l ∧
  s.regs.get 13 = Pools.lowEnd l ∧ s.regs.get 14 = l.main.start ∧
  s.regs.get 18 = Pools.highEnd l ∧ readyMem s.mem (Allocator.tableMem vs)

private def choices (p : Route) (l : RegionLayout) (m : Memory) :=
  let a := mv (start l.main)
  let z := mv (lowStop p.mid l.main)
  let u := if p.takeMid then cut else 0
  let w := if p.takeMid then mv (stop l.main) else 0
  let i := if p.takeLast then mv (highBase p.tail (high l)) else u
  let j := if p.takeLast then mv (stop (high l)) else w
  round .below (low l) 0 0 0 0 false false <|
  round p.mid l.main (mv (start (low l))) (mv (mv (stop (low l)))) 0 0 false p.takeMid <|
  round p.tail (high l) a z u w true p.takeLast <|
  Allocator.sp = Allocator.sp ∧ KA.allocator = KA.allocator ∧ i = Pools.highStart l ∧
    j = Pools.highEnd l ∧ i = Pools.highStart l ∧ z = Pools.lowEnd l ∧ a = l.main.start ∧
    j = Pools.highEnd l ∧ m = m

def splitPC := KA.allocatorInit + 0x12a

def setupRegs (r : RegMap) :=
  (((r.set 2 Allocator.sp).set 8 KA.allocator).set 10 1).set 11 0

def lockedMem (xs d vs : Bytes) : Memory :=
  ⟨phys Allocator.sp,0xa0,xs⟩ :: ⟨Allocator.lockPA,4,write (Publish.bytes 0) 0 4 1⟩ ::
    ⟨Allocator.lockPA + 8,56,d⟩ :: Allocator.tableMem vs

private theorem checked (p : Route) (l : RegionLayout) (r : RegMap) (xs d vs : Bytes) :
    let table := Allocator.seedFor l.regions vs
    obligations pick splitPC (ready l table) Allocator.checkPC
      ⟨setupRegs r, lockedMem (write xs 0x98 8 Allocator.retPC) d table⟩
      (scan p).flatten = choices p l (Allocator.tableMem table) := by
  dsimp only
  cases p <;> kernel_rfl

private theorem best_eq (a z : Addr) (h : a.toNat ≤ z.toNat) : best a z = z - a := by
  have hsub := BitVec.toNat_sub_of_le (x := z) (y := a) h
  have n : ¬ z.ult (z - a) = true := by rw [BitVec.ult_iff_toNat_lt, hsub]; omega
  simp only [best, applyWord_eq, ite_eq_right n]
  exact BitVec.allOnes_and

private theorem stop_eq (x : Region) (h : x.stop < 2^64) : (stop x).toNat = x.stop := by
  rw [stop, start, applyWord_eq, pack_eq, pack_eq, BitVec.toNat_add]
  unfold Region.stop at *
  omega

private theorem mv_eq (x : Addr) : mv x = x := by
  rw [mv,applyWord_eq]; apply BitVec.zero_add

private theorem upper_eq (x : Addr) : upper x = 0 ↔ x.toNat < 2^32 := by
  rw [upper, withWord_eq, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show (0 : Addr).toNat = 0 by rfl]
  omega

private def side : Side → Nat → Nat → Prop
  | .below, _, z => z < 2^32
  | .crossing, a, z => a < 2^32 ∧ 2^32 ≤ z
  | .atCut, a, _ => a = 2^32
  | .above, a, _ => 2^32 < a

private theorem cmp (a z : Addr) (ha : a.toNat ≤ z.toNat) :
    (best a z).toNat = z.toNat - a.toNat := by
  rw [best_eq a z ha,BitVec.toNat_sub_of_le (show a ≤ z from ha)]

private theorem lower_ok {k : Side} {x : Region} {a z : Addr} {keep : Bool} {rest : Prop}
    (ha : a.toNat ≤ z.toNat) (hx : x.start.toNat < x.stop) (top : x.stop < 2^64)
    (which : side k x.start.toNat x.stop) (lo : k = .below ∨ k = .crossing)
    (hk : decide (lowBytes x ≤ z.toNat - a.toNat) = keep) (hr : rest) :
    lower k x a z keep rest := by
  have hs := stop_eq x top
  have bound : x.start.toNat < 2^32 := by
    rcases lo with rfl|rfl <;> simp only [side] at which <;> omega
  have endEq : (lowStop k x).toNat = min x.stop (2^32) := by
    rcases lo with rfl|rfl <;> simp only [side,lowStop,mv_eq,hs] at which ⊢
    · omega
    change 2^32 = _
    omega
  have le : x.start ≤ lowStop k x := by
    change x.start.toNat ≤ (lowStop k x).toNat
    omega
  simp only [lower,start,pack_eq,applyWord_eq,bcond,_root_.bne_eq, Bool.not_eq_false',
    beq_iff_eq,upper_eq,BitVec.ult_iff_toNat_lt,hs]
  refine ⟨bound,?_,hx,?_,hr⟩
  · rcases lo with rfl|rfl <;> simp only [side] at which
    · rw [BitVec.ult_iff_toNat_lt,hs]; exact which
    · apply Bool.eq_false_iff.mpr
      rw [ne_eq,BitVec.ult_iff_toNat_lt,hs]
      exact Nat.not_lt_of_ge which.2
  rw [← hk,Bool.eq_iff_iff,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    BitVec.ult_iff_toNat_lt,cmp a z ha,BitVec.toNat_sub_of_le le,endEq,decide_eq_true_eq,lowBytes,Nat.not_lt]

private theorem higher_ok {k : Side} {x : Region} {u w : Addr} {take : Bool} {rest : Prop}
    (hu : u.toNat ≤ w.toNat) (hx : x.start.toNat < x.stop) (top : x.stop < 2^64)
    (which : side k x.start.toNat x.stop) (hi : k ≠ .below)
    (ht : decide (w.toNat-u.toNat < x.stop - max x.start.toNat (2^32)) = take)
    (hr : rest) : higher k x u w take rest := by
  have hs := stop_eq x top
  have bound : 2^32 ≤ x.stop := by
    cases k <;> simp only [side] at which <;> first | contradiction | omega
  have beginEq : (highBase k x).toNat = max x.start.toNat (2^32) := by
    have hc : cut.toNat = 2^32 := rfl
    cases k <;> simp only [side,highBase,hc,start,pack_eq] at which ⊢ <;>
      first | contradiction | omega
  have le : (highBase k x).toNat ≤ (stop x).toNat := by omega
  refine ⟨?_,?_,?_ ,hr⟩
  · rw [bcond, Bool.eq_false_iff,ne_eq,beq_iff_eq,upper_eq,hs]
    omega
  · rw [bcond,start,pack_eq,Bool.eq_iff_iff,BitVec.ult_iff_toNat_lt]
    have hc : cut.toNat = 2^32 := rfl
    cases k <;> simp only [side,hc,Bool.false_eq_true,iff_false,iff_true] at which ⊢ <;>
      first | contradiction | omega
  · rw [bcond,← ht]
    apply congrArg Bool.not
    rw [Bool.eq_iff_iff,BitVec.ult_iff_toNat_lt,
      cmp u w hu,cmp _ _ le,hs,beginEq,decide_eq_true_eq]

private theorem test {k : Side} {x : Region} {a z u w : Addr}
    {keep take : Bool} {rest : Prop}
    (ha : a.toNat ≤ z.toNat) (hu : u.toNat ≤ w.toNat)
    (hx : x.start.toNat < x.stop) (top : x.stop < 2^64)
    (which : side k x.start.toNat x.stop)
    (hk : decide (lowBytes x ≤ z.toNat - a.toNat) = keep)
    (ht : decide (w.toNat-u.toNat < x.stop - max x.start.toNat (2^32)) = take)
    (hr : rest) : round k x a z u w keep take rest := by
  cases k with
  | below =>
    refine lower_ok ha hx top which (.inl rfl) hk ⟨?_,hr⟩
    rw [bcond, beq_iff_eq, upper_eq, stop_eq x top]
    exact which
  | crossing =>
    exact lower_ok ha hx top which (.inr rfl) hk (higher_ok hu hx top which (by intro h; cases h) ht hr)
  | atCut | above =>
    refine ⟨?_,higher_ok hu hx top which (by intro h; cases h) ht hr⟩
    rw [bcond, _root_.bne_eq, Bool.not_eq_true',Bool.eq_false_iff,ne_eq,beq_iff_eq,upper_eq,
      start,pack_eq]
    simp only [side] at which
    omega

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

private theorem wordEq (x : Region) (top : x.stop < 2^64) :
    stop x = BitVec.ofNat 64 x.stop := by
  apply BitVec.eq_of_toNat_eq
  rw [stop_eq x top,BitVec.toNat_ofNat,Nat.mod_eq_of_lt top]

private theorem ends {l : RegionLayout} (v : l.Valid) (p : Prefer l) :
    let q := route l
    lowStop q.mid l.main = Pools.lowEnd l ∧
    highBase q.tail (high l) = BitVec.ofNat 64 (Pools.lastBase l) := by
  have ht := v.top
  have hb := v.blob
  have he := v.after
  obtain ⟨mid,tail,_⟩ := itinerary v p
  dsimp only at *
  constructor
  · cases eq : (route l).mid <;> rw [eq] at mid <;> simp only [side] at mid
    · rw [lowStop,mv_eq,wordEq _ (by rw [v.mainSize.2.2]; omega),v.mainSize.2.2,
        Pools.lowEnd,Nat.min_eq_left (Nat.le_of_lt mid)]
    · rw [Pools.lowEnd,Nat.min_eq_right mid.2]; rfl
    all_goals have := p.1; omega
  · cases eq : (route l).tail <;> rw [eq] at tail <;> simp only [side] at tail
    all_goals simp only [highBase,high,start,pack_eq,span,Pools.lastBase]
    · rw [Nat.max_eq_right (by omega)]; rfl
    · rw [Nat.max_eq_right (by omega)]; rfl
    · rw [Nat.max_eq_right (by omega)]; rfl
    · rw [Nat.max_eq_left (by omega)]

private theorem justified {l : RegionLayout} (v : l.Valid) (p : Prefer l) (m : Memory) :
    choices (route l) l m := by
  have ha := v.before
  have hb := v.kernel
  have hc := v.gap
  have hd := v.blob
  have he := v.after
  have ht := v.top
  have hlo := p.1
  have first : (low l).start.toNat = l.ram.base ∧
      (low l).size.toNat = l.kernelStart - l.ram.base ∧ (low l).stop = l.kernelStart :=
    span_eq ha (by omega) _
  have last : (high l).start.toNat = l.dtbEnd ∧
      (high l).size.toNat = l.ram.limit - l.dtbEnd ∧ (high l).stop = l.ram.limit :=
    span_eq he ht _
  have hm := v.mainSize
  have e := stop_eq (low l) (by omega)
  obtain ⟨mid,tail,takeM,takeL,_⟩ := itinerary v p
  obtain ⟨midEnd,lastStart⟩ := ends v p
  have h0 : (0 : Addr).toNat = 0 := rfl
  have h1 : cut.toNat = 2^32 := rfl
  have h2 := Pools.lowEnd_eq l
  have h3 := stop_eq l.main (by omega)
  have h4 := wordEq l.main (by omega)
  have h5 := wordEq (high l) (by omega)
  simp only [choices,mv_eq,start,pack_eq,midEnd,lastStart]
  refine test (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) ?_ ?_ ?_ ?_
  · simp only [side]; omega
  · rw [decide_eq_false_iff_not,lowBytes]; omega
  · rw [decide_eq_false_iff_not]; omega
  refine test (by omega) (Nat.le_refl _) (by omega) (by omega) ?_ ?_ ?_ ?_
  · rwa [hm.1,hm.2.2]
  · have := p.2.1
    rw [decide_eq_false_iff_not,lowBytes]
    omega
  · rw [← takeM,hm.1,hm.2.2,h0,Nat.max_eq_right (Nat.le_of_lt hlo)]
    simp only [Nat.sub_self,decide_eq_decide]
    omega
  have highLen :
      (if (route l).takeMid then stop l.main else (0 : Addr)).toNat -
      (if (route l).takeMid then cut else (0 : Addr)).toNat = Pools.middleBytes l := by
    rw [← takeM]
    unfold Pools.middleBytes
    simp only [decide_eq_true_eq]
    split <;> omega
  refine test (by omega) ?_ (by omega) (by omega) ?_ ?_ ?_ ?_
  · rw [← takeM]
    simp only [decide_eq_true_eq]
    split <;> omega
  · rwa [last.1,last.2.2]
  · have := p.2.2
    rw [decide_eq_true_eq,lowBytes]
    omega
  · rw [highLen,last.1,last.2.2]
    exact takeL
  simp only [← takeM,← takeL,decide_eq_true_eq,h4,h5,hm.2.2,last.2.2,
    Pools.highStart,Pools.highEnd,apply_ite (BitVec.ofNat 64),cut]
  exact ⟨trivial,trivial,rfl,rfl,rfl,trivial,trivial,rfl,trivial⟩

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

theorem scanRun {l : RegionLayout} (v : l.Valid) (p : Prefer l) (r : RegMap) (xs d vs : Bytes) :
    let table := Allocator.seedFor l.regions vs
    ∃ t, Early.run Allocator.checkPC
      ⟨setupRegs r, lockedMem (write xs 0x98 8 Allocator.retPC) d table⟩
      (scan (route l)).flatten = some (splitPC,t) ∧ ready l table t :=
  Conditions.sound (Eq.mpr (checked (route l) l r xs d vs) (justified v p _))

end M0.Runtime.Geometry.Selection
