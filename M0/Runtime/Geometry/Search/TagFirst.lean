import M0.Code.Advance
import M0.Runtime.Geometry.Search.First
import M0.Runtime.Geometry.Search.TagMin

/-! The first containing row establishes the initial tag. Before a hit
the machine skips both later and already expired spans. With no hit it
leaves the default value 1 in t2. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

def seekTag (q : Context) (i : Nat) (s : Early.State) : Prop :=
  tagged q 1 s ∧ s.regs.get 28 = ptr i + 40 ∧ s.regs.get 29 = word i ∧
    s.regs.get 30 = left q.k i ∧ s.regs.get 31 = ptr i

def probeTag (x : Addr) (a : Region) :=
  normalizeRegions_at155 ++ (if x.ult a.start then [] else normalizeRegions_at159)

private def tested (q : Context) (i : Nat) (s : Early.State) : Prop :=
  tagged q 1 s ∧ s.regs.get 28 = ptr i + 40 ∧ s.regs.get 29 = word i ∧
    s.regs.get 30 = left q.k i ∧ s.regs.get 31 = ptr (i+1) ∧ s.regs.get 21 = ptr i

private theorem probe (q : Context) (i : Nat) (a : Region) (hi : i < 512)
    (ha : a.atOffset q.dst (i*24)) {s : Early.State} (hs : seekTag q i s) :
    ∃ t, Early.run tagScanPC s (probeTag q.x a) =
      some ((if covers q.x a then (rv_next% base [162]) else (rv_next% base [151])),t) ∧ tested q i t := by
  obtain ⟨r,m⟩ := s
  obtain ⟨fr,h28,h29,h30,h31⟩ := hs
  have hx := fr.1.2.2.1
  have hm := fr.1.2.2.2.2
  dsimp only at hx hm h28 h29 h30 h31
  subst m
  obtain ⟨fa,fb,_⟩ := fields i hi
  have head (tail : List Site) :
      Early.run tagScanPC ⟨r,q.mem⟩ (normalizeRegions_at155 ++ tail) =
        Early.run (rv_next% base [156]) ⟨r.set 21 (mv (r.get 31)),q.mem⟩
          (normalizeRegions_at155[1] :: normalizeRegions_at155[2] :: normalizeRegions_at155[3] :: tail) := by kernel_rfl
  have move (u : RegMap) (tail : List Site) :
      Early.run (rv_next% base [157]) ⟨u,q.mem⟩ (normalizeRegions_at155[2] :: normalizeRegions_at155[3] :: tail) =
      Early.run (rv_next% base [158]) ⟨u.set 31 (plus (u.get 31) 24),q.mem⟩ (normalizeRegions_at155[3] :: tail) := by kernel_rfl
  rw [probeTag,head,mv_word,h31]
  unfold Context.mem
  rw [load .ld 22 31 0 (ptr i) (rv_next% base [157]) fa ha.1 (by
    change r.get 31 + _ = _
    rw [h31]; exact BitVec.add_zero _)]
  unfold Context.mem at move
  rw [move,plus_eq,show (((r.set 21 (ptr i)).set 22 (Load.ld.extend a.start)).get 31) = ptr i from h31,ptr_succ]
  rw [branch .BLTU 15 22 0x1fee (rv_next% base [151]) (rv_next% base [159]) (q.x.ult a.start)
    (by change (r.get 15).ult a.start = _; rw [hx])]
  have hit (u : RegMap) :
      Early.run (rv_next% base [160]) ⟨u,q.mem⟩ [normalizeRegions_at159[1],normalizeRegions_at159[2]] =
        Early.run (rv_next% base [161]) ⟨u.set 22 (plus (u.get 22) (u.get 23)),q.mem⟩ [normalizeRegions_at159[2]] := by
    kernel_rfl
  cases h : q.x.ult a.start with
  | true =>
    simp only [covers,h,ite_true,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
    exact ⟨_,rfl,fr,h28,h29,h30,rfl,rfl⟩
  | false =>
    simp only [covers,h,ite_false,Bool.not_false,Bool.true_and,Bool.false_eq_true]
    unfold Context.mem at hit
    rw [show normalizeRegions_at159 = [normalizeRegions_at159[0],normalizeRegions_at159[1],normalizeRegions_at159[2]] from rfl]
    rw [load .ld 23 21 8 (ptr i + 8) (rv_next% base [160]) fb ha.2.1 (by rfl),hit]
    rw [branch .BGEU 15 22 0x1fe4 (rv_next% base [151]) (rv_next% base [162]) (!(q.x.ult (a.start + a.size)))
      (by change (!((r.get 15).ult (plus a.start a.size))) = _; rw [hx,plus_eq])]
    cases q.x.ult (a.start + a.size) <;> exact ⟨_,rfl,fr,h28,h29,h30,rfl,rfl⟩

private theorem skip {q : Context} {i : Nat} {s : Early.State} (hs : tested q i s)
    (hi : i < q.k) (cap : q.k ≤ 512) :
    ∃ t, Early.run (rv_next% base [151]) s normalizeRegions_at151 =
      some ((if i+1 = q.k then boundPC else tagScanPC),t) ∧ seekTag q (i+1) t := by
  obtain ⟨r,m⟩ := s
  obtain ⟨fr,h28,h29,h30,h31,_⟩ := hs
  have h10 : r.get 10 = ptr q.k := fr.1.1.2.2.2.2.2.1
  dsimp only at h28 h29 h30 h31
  have step : Early.run (rv_next% base [151]) ⟨r,m⟩ normalizeRegions_at151 = Early.run (rv_next% base [154])
      ⟨((r.set 30 (plus (r.get 30) 0xffffffffffffffe8)).set 28 (plus (r.get 28) 24)).set 29
        (plus (r.get 29) 1),m⟩ [normalizeRegions_at151[3]] := by kernel_rfl
  rw [step,h28,h29,h30,left_succ,ptr_add,inc]
  rw [branch .BEQ 31 10 0x7e boundPC tagScanPC (decide (i+1=q.k))
    (by change bcond .BEQ (r.get 31) (r.get 10) = _; rw [h31,h10,ptr_eq _ _ hi cap])]
  simp only [decide_eq_true_eq]
  exact ⟨_,rfl,fr,rfl,rfl,rfl,h31⟩

private theorem scaleTag {q : Context} {i : Nat} {s : Early.State} {tag : BitVec 8}
    (fr : tagged q tag s) (h28 : s.regs.get 28 = ptr i + 40)
    (h29 : s.regs.get 29 = word i) (h30 : s.regs.get 30 = left q.k i)
    (hi : i < q.k) (cap : q.k ≤ 512) :
    ∃ t, Early.run (rv_next% base [164]) s normalizeRegions_at164 = some (tagMinPC,t) ∧ tagInv q (i+1) tag t := by
  obtain ⟨r,m⟩ := s
  have ⟨hr,hm⟩ := Context.frame_eq fr.1
  have h7 := fr.2
  dsimp only at hr hm h7 h28 h29 h30
  have h5 : r.get 5 = 0xaaaaaaaaaaaaaaab := fr.1.1.2.1
  have first : Early.run (rv_next% base [164]) ⟨r,m⟩ normalizeRegions_at164 =
      Early.run (rv_next% base [165]) ⟨r.set 30 (mulHi (r.get 30) (r.get 5)),m⟩ (normalizeRegions_at164.drop 1) := by kernel_rfl
  have eq (z : Addr) :
      let v := ((((q.regs r).set 7 (wide tag)).set 28 (ptr i + 40)).set 29 (word i)).set 30 z
      obligations (fun _ => true) tagMinPC (tagInv q (i+1) tag) (rv_next% base [165])
        ⟨v,q.mem⟩ (normalizeRegions_at164.drop 1) =
        (q.kept ∧ wide tag = wide tag ∧ ptr i + 40 = ptr (i+1) + 16 ∧
          plus (plus (plus (widen (word i)) destination) (scaledHi z)) (24+16)
            = ptr q.k + 16) := by dsimp only; kernel_rfl
  have p : ptr i + 40 = ptr (i+1) + 16 := by rw [← ptr_succ,BitVec.add_assoc]; rfl
  specialize eq (mulHi (left q.k i) 0xaaaaaaaaaaaaaaab)
  dsimp only at eq
  rw [hr,set_known r _ _ h7,set_known r _ _ h28,set_known r _ _ h29] at eq
  rw [first,hm,h30,h5]
  exact Conditions.sound (Eq.mpr eq ⟨q.kept_ok,rfl,p,limit_at i q.k hi cap 16⟩)

private theorem hit {q : Context} {i : Nat} {a : Region} {s : Early.State}
    (hs : tested q i s) (hi : i < q.k) (cap : q.k ≤ 512)
    (ha : a.atOffset q.dst (i*24)) (tail : List Region) (rows : Rows q.dst (i+1) tail) (len : i + 1 + tail.length = q.k) :
    ∃ t, Early.run (rv_next% base [162]) s
        (normalizeRegions_at162 ++ ((if tail.isEmpty then [] else normalizeRegions_at164) ++ (tagFold q.x).trace a.tag tail)) =
        some (boundPC,t) ∧ tagged q (tail.foldl (tagFold q.x).update a.tag) t := by
  obtain ⟨r,m⟩ := s
  obtain ⟨fr,h28,h29,h30,h31,h21⟩ := hs
  have h10 : r.get 10 = ptr q.k := fr.1.1.2.2.2.2.2.1
  have hm := fr.1.2.2.2.2
  dsimp only at h21 h28 h29 h30 h31 hm
  subst m
  unfold Context.mem
  rw [show normalizeRegions_at162 = [normalizeRegions_at162[0],normalizeRegions_at162[1]] from rfl,List.cons_append,List.cons_append,List.nil_append,
    load .lbu 7 21 16 (ptr i + 16) (rv_next% base [163]) (fields i (by omega)).2.2 (readTag ha)
      (by rw [effective,h21]; rfl)]
  rw [branch .BEQ 31 10 0x60 boundPC (rv_next% base [164]) (decide (i+1=q.k))
    (by change bcond .BEQ (r.get 31) (r.get 10) = _; rw [h31,h10,ptr_eq _ _ hi cap])]
  simp only [decide_eq_true_eq]
  have st : tagged q a.tag ⟨r.set 7 (wide a.tag),q.mem⟩ := ⟨fr.1,rfl⟩
  cases tail with
  | nil =>
    rw [ite_eq_left (by simpa using len)]
    exact ⟨_,rfl,st⟩
  | cons b rest =>
    simp only [List.length_cons] at len
    rw [ite_eq_right (by omega)]
    obtain ⟨u,h,hu⟩ := scaleTag st h28 h29 h30 hi cap
    refine chain h ?_
    have tailRun := Fold.execute (tagStep q) cap (rs := b :: rest) rows len hu
    · rw [Fold.pc,ite_eq_right (by omega)] at tailRun
      obtain ⟨t,run,ht⟩ := tailRun
      exact ⟨t,run,ht.1,ht.2.1⟩


def tagTrace (x : Addr) : List Region → List Site
  | [] => []
  | a :: rest =>
    probeTag x a ++
      if covers x a then
        normalizeRegions_at162 ++ ((if rest.isEmpty then [] else normalizeRegions_at164) ++ (tagFold x).trace a.tag rest)
      else normalizeRegions_at151 ++ tagTrace x rest

def tagResult (x : Addr) : List Region → BitVec 8
  | [] => 1
  | a :: rest =>
    if covers x a then rest.foldl (tagFold x).update a.tag
    else tagResult x rest

private theorem seek {q : Context} {i : Nat} {rs : List Region} {s : Early.State}
    (hs : seekTag q i s) (rows : Rows q.dst i rs) (len : i + rs.length = q.k) (cap : q.k ≤ 512) :
    ∃ t, Early.run (if i = q.k then boundPC else tagScanPC) s (tagTrace q.x rs) =
      some (boundPC,t) ∧ tagged q (tagResult q.x rs) t := by
  induction rs generalizing s i with
  | nil =>
    rw [ite_eq_left (by simpa using len)]
    exact ⟨s,rfl,hs.1⟩
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := rows
    simp only [List.length_cons] at len
    have hi : i < q.k := by omega
    obtain ⟨u,h,hu⟩ := probe q i a (by omega) ha hs
    rw [ite_eq_right (by omega),tagTrace,tagResult]
    refine chain h ?_
    cases hh : covers q.x a with
    | true =>
      simp only [ite_true]
      exact hit hu hi cap ha rest hr (by omega)
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      obtain ⟨v,hv,st⟩ := skip hu hi cap
      exact chain hv (ih st hr (by omega))

def tagCode (x : Addr) (rs : List Region) := (normalizeRegions_at144 ++ normalizeRegions_at146) ++ tagTrace x rs

theorem tagSearch (q : Context) (rs : List Region) (rows : Rows q.dst 0 rs)
    (len : rs.length = q.k) (nonempty : 0 < q.k) (cap : q.k ≤ 512)
    {s : Early.State} (hs : q.frame s) :
    ∃ t, Early.run cursor s (tagCode q.x rs) = some (boundPC,t) ∧
      tagged q (tagResult q.x rs) t := by
  have pos : bcond .BEQ (word (q.k*24)) 0 = false := by
    rw [bcond,Bool.eq_false_iff,ne_eq,beq_iff_eq]
    intro h
    have eq := congrArg BitVec.toNat h
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq
    change q.k * 24 = 0 at eq
    omega
  obtain ⟨r,m⟩ := s
  have ⟨hr,hm⟩ := Context.frame_eq hs
  dsimp only at hr hm
  have e : obligations (fun _ => true) tagScanPC (seekTag q 0) cursor
      ⟨q.regs r,q.mem⟩ (normalizeRegions_at144 ++ normalizeRegions_at146) =
      (bcond .BEQ (word (q.k*24)) 0 = false ∧ (q.kept ∧ (1 : Addr) = wide 1) ∧
        mv (destination + 40) = ptr 0 + 40 ∧ (0 : Addr) = word 0 ∧
        mv (word ((q.k-1)*24)) = left q.k 0 ∧ mv destination = ptr 0) := by kernel_rfl
  rw [hr,mv_word,mv_word,left_zero,mv_word] at e
  obtain ⟨u,run,st⟩ := Conditions.sound (Eq.mpr e ⟨pos,⟨q.kept_ok,rfl⟩,rfl,rfl,rfl,rfl⟩)
  rw [hm]
  refine chain run ?_
  have result := seek st rows (by omega) cap
  rw [ite_eq_right (by omega)] at result
  exact result

end Search
end M0.Runtime.Geometry.Normalize
