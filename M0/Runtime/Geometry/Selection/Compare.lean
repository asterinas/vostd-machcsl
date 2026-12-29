import M0.Runtime.Geometry.Selection.Spec

/-! Prove both saturating length comparisons after the two payload loads.
The four sides distinguish a start exactly at the cut from a start above it. -/
namespace M0.Runtime.Geometry.Selection
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Conditions M0.Allocator.Sites
open M0.FrameMeta.Extrema (Row Rows limit cursor)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

private def pick (pc : Addr) : Bool :=
  [rv_pc% KA.allocatorInit [69], rv_pc% KA.allocatorInit [71], rv_pc% KA.allocatorInit [73],
   rv_pc% KA.allocatorInit [79], rv_pc% KA.allocatorInit [85], rv_pc% KA.allocatorInit [86],
   rv_pc% KA.allocatorInit [96]].contains pc

private def mv (x : Addr) := applyWord (· + ·) 0 x
private def upper (x : Addr) := withWord x (fun y => y >>> 32)
private def start (x : Region) := x.start
private def stop (x : Region) := applyWord (· + ·) x.size (start x)

private def best (a z : Addr) : Addr :=
  let len := applyWord (· - ·) z a
  let borrow := if z.ult len then (1 : Addr) else 0
  let mask := applyWord (· + ·) borrow 0xffffffffffffffff
  applyWord (· &&& ·) mask len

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

private theorem best_eq (a z : Addr) (h : a.toNat ≤ z.toNat) : best a z = z - a := by
  have hsub := BitVec.toNat_sub_of_le (x := z) (y := a) h
  have n : ¬ z.ult (z - a) = true := by rw [BitVec.ult_iff_toNat_lt, hsub]; omega
  simp only [best, applyWord_eq, ite_eq_right n]
  exact BitVec.allOnes_and

private theorem stop_eq (x : Region) (h : x.stop < 2^64) : (stop x).toNat = x.stop := by
  rw [stop, start, applyWord_eq, BitVec.toNat_add]
  unfold Region.stop at *
  omega

private theorem mv_eq (x : Addr) : mv x = x := by
  rw [mv,applyWord_eq]; apply BitVec.zero_add

private theorem upper_eq (x : Addr) : upper x = 0 ↔ x.toNat < 2^32 := by
  rw [upper, withWord_eq, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show (0 : Addr).toNat = 0 by rfl]
  omega

def side : Side → Nat → Nat → Prop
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
  simp only [lower,start,applyWord_eq,bcond,_root_.bne_eq, Bool.not_eq_false',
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
    cases k <;> simp only [side,highBase,hc,start] at which ⊢ <;>
      first | contradiction | omega
  have le : (highBase k x).toNat ≤ (stop x).toNat := by omega
  refine ⟨?_,?_,?_ ,hr⟩
  · rw [bcond, Bool.eq_false_iff,ne_eq,beq_iff_eq,upper_eq,hs]
    omega
  · rw [bcond,start,Bool.eq_iff_iff,BitVec.ult_iff_toNat_lt]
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
      start]
    simp only [side] at which
    omega


private def liveRegs (r : RegMap) (p e : Addr) (s : Winners) :=
  let r := (((r.set 5 8).set 6 cut).set 11 p).set 17 e
  let r := (((r.set 9 s.u).set 10 s.w).set 12 s.u).set 13 s.z
  (((r.set 14 s.a).set 15 s.z).set 16 s.a).set 18 s.w

private theorem live_eq {r : RegMap} {p e : Addr} {s : Winners} (h : Live r p e s) :
    liveRegs r p e s = r := by
  obtain ⟨h5,h6,h11,h17,h9,h10,h12,h13,h14,h15,h16,h18⟩ := h
  simp only [liveRegs,cut,set_known r _ _ h5,set_known r _ _ h6,set_known r _ _ h11,
    set_known r _ _ h17,set_known r _ _ h9,set_known r _ _ h10,set_known r _ _ h12,
    set_known r _ _ h13,set_known r _ _ h14,set_known r _ _ h15,set_known r _ _ h16,
    set_known r _ _ h18]

private def raw (k : Side) (x : Region) (s : Winners) (keep take : Bool) : Winners :=
  let lo := match k with | .below | .crossing => !keep | _ => false
  let hi := match k with | .below => false | _ => take
  ⟨if lo then mv x.start else s.a,if lo then mv (lowStop k x) else s.z,
   if hi then mv (highBase k x) else s.u,if hi then mv (stop x) else s.w⟩

def comparePC := rv_pc% KA.allocatorInit [67]

private def loaded (r : RegMap) (x : Region) := (r.set 7 x.start).set 28 x.size

private theorem checks (bank : RamBank) (m : Memory) (r : RegMap) (p e : Addr)
    (s : Winners) (x : Region) (k : Side) (keep take : Bool) :
    let w := raw k x s keep take
    obligationsIn bank pick nextPC (fun t => Live t.regs p e w ∧ t.mem = m)
      comparePC ⟨loaded (liveRegs r p e s) x,m⟩ ((visit k (!keep) take).flatten.drop 2) =
      round k x s.a s.z s.u s.w keep take
        ((8 = (8 : Addr) ∧ cut = cut ∧ p = p ∧ e = e ∧
          w.u = w.u ∧ w.w = w.w ∧ w.u = w.u ∧ w.z = w.z ∧ w.a = w.a ∧
          w.z = w.z ∧ w.a = w.a ∧ w.w = w.w) ∧ m = m) := by
  dsimp only
  cases k <;> cases keep <;> cases take <;> kernel_rfl

private theorem classified (x : Region) : side (classify x) x.start.toNat x.stop := by
  unfold classify
  repeat' split
  all_goals simp only [side]; omega

theorem classify_eq {x : Region} {k : Side} (h : side k x.start.toNat x.stop) (ok : SoundRow x) :
    classify x = k := by
  have lt := ok.1
  cases k <;> simp only [side] at h <;> unfold classify
  all_goals repeat' split
  all_goals first | rfl | omega

private theorem raw_eq (s : Winners) {x : Region} (h : SoundRow x) :
    raw (classify x) x s (s.keep x) (s.take x) =
      s.replace x (s.keep x) (s.take x) := by
  obtain ⟨hx,ht⟩ := h
  have endEq : stop x = BitVec.ofNat 64 x.stop := by
    apply BitVec.eq_of_toNat_eq
    rw [stop_eq x ht,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht]
  have which := classified x
  cases hk : classify x <;> rw [hk] at which <;> simp only [side] at which
  · have no : s.take x = false := by
      rw [Winners.take,decide_eq_false_iff_not,highBytes]; omega
    simp only [raw,Winners.replace,no,lowStop,mv_eq,endEq,
      Nat.min_eq_left (Nat.le_of_lt which)]
    cases s.keep x <;> rfl
  · simp only [raw,Winners.replace,lowStop,highBase,mv_eq,endEq,
      Nat.min_eq_right which.2,Nat.max_eq_right (Nat.le_of_lt which.1)]
    cases s.keep x <;> rfl
  · have no : s.keep x = true := by
      rw [Winners.keep,decide_eq_true_eq,lowBytes]; omega
    simp only [raw,Winners.replace,no,highBase,mv_eq,endEq,which,Nat.max_self]
    rfl
  · have no : s.keep x = true := by
      rw [Winners.keep,decide_eq_true_eq,lowBytes]; omega
    simp only [raw,Winners.replace,no,highBase,start,mv_eq,endEq,
      Nat.max_eq_left (Nat.le_of_lt which),BitVec.ofNat_toNat,BitVec.setWidth_eq,ite_true,Bool.false_eq_true,ite_false]

theorem comparePools {r : RegMap} {p e : Addr} {s : Winners} {x : Region}
    (bank : RamBank) (m : Memory) (live : Live r p e s) (v : s.Valid)
    (ok : SoundRow x) (tag : x.tag = 8) :
    ∃ q, Early.run comparePC ⟨(r.set 7 x.start).set 28 x.size,m⟩
      ((visitBody x s).drop 2) bank = some (nextPC,⟨q,m⟩) ∧ Live q p e (s.step x) := by
  have eq := checks bank m r p e s x (classify x) (s.keep x) (s.take x)
  dsimp only at eq
  rw [live_eq live,raw_eq s ok] at eq
  obtain ⟨⟨q,t⟩,exec,h,mem⟩ := soundIn (Eq.mpr eq
    (test v.1 v.2 ok.1 ok.2 (classified x) rfl rfl ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩))
  change t = m at mem
  subst t
  rw [visitBody,ite_eq_left tag,Winners.step,ite_eq_left tag]
  exact ⟨q,exec,h⟩

end M0.Runtime.Geometry.Selection
