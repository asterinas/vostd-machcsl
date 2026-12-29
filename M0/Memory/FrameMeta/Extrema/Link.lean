import M0.Memory.FrameMeta.Extrema.Steps
import M0.Memory.FrameMeta.Extrema.Proof

/-! Link the two scan contracts to the existing frame-metadata code.
Sorted, nonoverlapping input makes the low comparison strictly true
and the high comparison false on every contributing record. -/
namespace M0.FrameMeta.Extrema
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize M0.Runtime
open M0.FrameMeta.Sites

set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

variable {bank : RamBank} {m : Memory} {r : RegMap} {p endPtr : PAddr}
    {lo hi : Nat} {x : Region} {a : Pass}

private theorem saved {d : Reg} (hd : 10 ≤ d.toNat) (r : RegMap) (w : PAddr) :
    Saved r (r.set d w) := by
  intro j hj
  have ne : j ≠ d := fun eq => Nat.not_le_of_lt (eq ▸ hj) hd
  simp only [RegMap.get,RegMap.set,ite_eq_right ne]

private theorem trans {r s t : RegMap} (h : Saved r s) (g : Saved s t) : Saved r t :=
  fun j hj => (g j hj).trans (h j hj)

private theorem sum (x : Region) :
    applyWord (· + ·) x.start x.size = BitVec.ofNat 64 x.stop := by
  rw [applyWord_eq,Region.stop,BitVec.ofNat_add]
  simp

private theorem before (n : lo < hi) (le : hi ≤ x.start.toNat) :
    bcond .BLTU (BitVec.ofNat 64 lo) x.start = true := by
  have lt := Nat.lt_of_lt_of_le n le
  rw [bcond,BitVec.ult_iff_toNat_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans lt x.start.isLt)]
  exact lt

private theorem after (e : validEntry x) (le : hi ≤ x.start.toNat) :
    bcond .BLTU (BitVec.ofNat 64 x.stop) (BitVec.ofNat 64 hi) = false := by
  have top := e.2.2.2
  have endLe := Nat.lt_of_le_of_lt le x.start.isLt
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,bcond,BitVec.ult_iff_toNat_lt,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt top,Nat.mod_eq_of_lt endLe]
  unfold Region.stop
  omega

private theorem compare (row : Row bank m p x) (n : lo < hi) (le : hi ≤ x.start.toNat)
    (e : validEntry x) (v : Live a r p endPtr lo hi) (yes : tracked x.tag = true) :
    ∃ q, Saved r q ∧ Live a q p endPtr lo (a.result hi [x]) ∧
      Early.run a.checkPC ⟨r,m⟩ a.cmp bank = some (a.advancePC,⟨q,m⟩) := by
  cases a with
  | low =>
    refine ⟨r.set 17 x.start,saved (by decide) _ _,v,?_⟩
    unfold Pass.cmp compareLo
    rw [readAt .ld 17 13 0xff0 (p-16) (rv_pc% KA.frameMeta [383]) row.start
      (by rw [effective,v.2.1,BitVec.sub_eq_add_neg]; rfl)]
    have test : bcond .BLTU ((r.set 17 x.start).get 10) ((r.set 17 x.start).get 17) = true := by
      change bcond .BLTU (r.get 10) x.start = true
      rw [v.1]; exact before n le
    exact branch .BLTU 10 17 0x1fe2 Pass.low.advancePC (rv_pc% KA.frameMeta [384]) true test
  | high =>
    let s := (r.set 15 x.start).set 16 x.size
    let q := s.set 15 (BitVec.ofNat 64 x.stop)
    let out := q.set 18 (BitVec.ofNat 64 x.stop)
    refine ⟨out,?_,?_,?_⟩
    · exact trans (saved (by decide) _ _) (trans (saved (by decide) _ _)
        (trans (saved (by decide) _ _) (saved (by decide) _ _)))
    · simp only [Pass.result,upper,yes,ite_true]
      exact ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,rfl⟩
    unfold Pass.cmp compareHi
    rw [readAt .ld 15 11 0xff0 (p-16) (rv_pc% KA.frameMeta [415]) row.start
      (by rw [effective,v.2.1,BitVec.sub_eq_add_neg]; rfl)]
    have addr : effective (r.set 15 (Load.ld.extend x.start)) 11 0xff8 = p-8 := by
      change r.get 11 + _ = _
      rw [v.2.1,BitVec.sub_eq_add_neg]; rfl
    rw [readAt .ld 16 11 0xff8 (p-8) (rv_pc% KA.frameMeta [416]) row.size addr]
    change Early.run (rv_pc% KA.frameMeta [417])
      ⟨s.set 15 (applyWord (· + ·) x.start x.size),m⟩ (compareHi.drop 3) bank = _
    rw [sum x]
    have test : bcond .BLTU (q.get 15) (q.get 18) = false := by
      change bcond .BLTU (BitVec.ofNat 64 x.stop) (r.get 18) = false
      rw [v.2.2.2.2.2]; exact after e le
    have skip : Early.run (rv_pc% KA.frameMeta [417]) ⟨q,m⟩ [(compareHi[3])] bank =
        some ((rv_pc% KA.frameMeta [418]),⟨q,m⟩) :=
      branch .BLTU 15 18 0x1fe0 Pass.high.advancePC (rv_pc% KA.frameMeta [418]) false test
    have update : Early.run (rv_pc% KA.frameMeta [418]) ⟨q,m⟩ (compareHi.drop 4) bank =
        some (Pass.high.advancePC,⟨out,m⟩) := by
      change some (Pass.high.advancePC,Early.State.mk
        (q.set 18 (applyWord (· + ·) 0 (BitVec.ofNat 64 x.stop))) m) = _
      have mv : applyWord (· + ·) 0 (BitVec.ofNat 64 x.stop) = BitVec.ofNat 64 x.stop := by
        rw [applyWord_eq]; exact BitVec.zero_add _
      rw [mv]
    exact run_chain skip update

private theorem advance (v : Live a r p endPtr lo hi) (m : Memory) (bank : RamBank) :
    ∃ q, Saved r q ∧ Live a q (p+24) endPtr lo hi ∧
      Early.run a.advancePC ⟨r,m⟩ a.advance bank =
        some ((if p+24 = endPtr then a.finish else a.entry),⟨q,m⟩) := by
  have eq (u v : PAddr) : (if p+24 = endPtr then u else v) =
      (if p+24 == endPtr then u else v) := by simp only [beq_iff_eq]
  cases a with
  | low =>
    refine ⟨r.set 13 (p+24),saved (by decide) _ _,⟨v.1,rfl,v.2.2⟩,?_⟩
    change Early.run (rv_pc% KA.frameMeta [376]) ⟨r.set 13 (applyWord (· + ·) (r.get 13) 24),m⟩
      (nextLo.drop 1) bank = _
    rw [applyWord_eq,v.2.1]
    have test : bcond .BEQ ((r.set 13 (p+24)).get 13) ((r.set 13 (p+24)).get 14) =
        (p+24 == endPtr) := by
      change ((p+24) == r.get 14) = _
      rw [v.2.2.1]
    rw [eq]
    exact branch .BEQ 13 14 0x1c5e _ _ _ test
  | high =>
    refine ⟨r.set 11 (p+24),saved (by decide) _ _,⟨v.1,rfl,v.2.2⟩,?_⟩
    change Early.run (rv_pc% KA.frameMeta [408]) ⟨r.set 11 (applyWord (· + ·) (r.get 11) 24),m⟩
      (nextHi.drop 1) bank = _
    rw [applyWord_eq,v.2.1]
    have test : bcond .BEQ ((r.set 11 (p+24)).get 11) ((r.set 11 (p+24)).get 12) =
        (p+24 == endPtr) := by
      change ((p+24) == r.get 12) = _
      rw [v.2.2.1]
    rw [eq]
    exact branch .BEQ 11 12 0x1c44 _ _ _ test

theorem linked (a : Pass) : Step a a.code := by
  intro bank m p endPtr lo hi x r row n le e v
  obtain ⟨s,sub,savedS,inS,probe⟩ := tagPath row v
  simp only [Pass.code,Pass.visit]
  by_cases yes : tracked x.tag = true
  · rw [ite_eq_left yes] at probe
    obtain ⟨t,savedT,inT,cmp⟩ := compare row n le e inS yes
    obtain ⟨u,savedU,inU,more⟩ := advance inT m bank
    rw [ite_eq_left yes]
    refine ⟨u,?_,trans savedS (trans savedT savedU),inU,
      run_chain probe (run_chain cmp more)⟩
    intro i mem
    simp only [List.mem_append] at mem ⊢
    rcases mem with h | h
    · exact (List.mem_append.mp (sub h)).elim Or.inl (fun f => .inr (.inl f))
    exact .inr (.inr h)
  · rw [ite_eq_right yes] at probe
    obtain ⟨u,savedU,inU,more⟩ := advance inS m bank
    have skip : a.result hi [x] = hi := by cases a <;> simp [Pass.result,upper,yes]
    rw [ite_eq_right (by simp [yes])]
    refine ⟨u,?_,trans savedS savedU,by rw [skip]; exact inU,run_chain probe more⟩
    intro i mem
    simp only [List.mem_append] at mem ⊢
    rcases mem with h | h
    · exact (List.mem_append.mp (sub h)).elim Or.inl (fun f => .inr (.inl f))
    exact .inr (.inr (.inr h))

end M0.FrameMeta.Extrema
