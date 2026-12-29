import M0.Code.Advance
import M0.Runtime.Geometry.Search.First
import M0.Runtime.Geometry.Search.BoundMin

/-! Find the first endpoint strictly above the cursor, then fold over
the suffix. No source ordering or non-overlap assumption is needed. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

def future (x : Addr) (a : Region) := x.ult a.start || x.ult (a.start + a.size)

def seekBound (q : Context) (tag : BitVec 8) (i : Nat) (s : Early.State) : Prop :=
  tagged q tag s ∧ s.regs.get 21 = ptr i ∧ s.regs.get 28 = ptr i + 32 ∧
    s.regs.get 30 = word i ∧ s.regs.get 31 = left q.k i

def probeBound (x : Addr) (a : Region) :=
  normalizeRegions_at193.drop 4 ++ (if x.ult a.start then [] else normalizeRegions_at202)

/-- In the boot instance the RAM row always has a future endpoint.
Unordered inputs can instead take the backward branch at +0x25a. -/
def skipBound : List Site :=
  rv_sites% KA.snapshot [(rv_pc% KA.normalizeRegions [203]), (rv_pc% KA.normalizeRegions [207])]

private def tested (q : Context) (tag : BitVec 8) (i : Nat) (a : Region) (s : Early.State) : Prop :=
  tagged q tag s ∧ s.regs.get 21 = ptr (i+1) ∧ s.regs.get 28 = ptr i + 32 ∧
    s.regs.get 30 = word i ∧ s.regs.get 31 = left q.k i ∧
    s.regs.get 29 = a.start ∧ s.regs.get 22 = a.start + a.size

private theorem probe (q : Context) (tag : BitVec 8) (i : Nat) (a : Region) (hi : i < 512)
    (ha : a.atOffset q.dst (i*24)) {s : Early.State} (hs : seekBound q tag i s) :
    ∃ t, Early.run boundScanPC s (probeBound q.x a) =
      some ((if future q.x a then (rv_next% base [208]) else (rv_next% base [203])),t) ∧ tested q tag i a t := by
  obtain ⟨r,m⟩ := s
  obtain ⟨fr,h21,h28,h30,h31⟩ := hs
  have hx := fr.1.2.2.1
  have hm := fr.1.2.2.2.2
  dsimp only at hx hm h21 h28 h30 h31
  subst m
  obtain ⟨fa,fb,_⟩ := fields i hi
  have move (u : RegMap) (m : Memory) (tail : List Site) :
      Early.run (rv_next% base [199]) ⟨u,m⟩ (normalizeRegions_at193[6] :: normalizeRegions_at193[7] :: normalizeRegions_at193[8] :: tail) =
      Early.run (rv_next% base [201])
        ⟨(u.set 21 (plus (u.get 21) 24)).set 22 (plus (u.get 22) (u.get 29)),m⟩
        (normalizeRegions_at193[8] :: tail) := by kernel_rfl
  unfold Context.mem
  rw [probeBound,show normalizeRegions_at193.drop 4 = [normalizeRegions_at193[4],normalizeRegions_at193[5],normalizeRegions_at193[6],normalizeRegions_at193[7],normalizeRegions_at193[8]] from rfl]
  simp only [List.cons_append,List.nil_append]
  rw [load .ld 29 21 0 (ptr i) (rv_next% base [198]) fa ha.1 (by
    rw [effective,h21]; exact BitVec.add_zero _)]
  rw [load .ld 22 21 8 (ptr i + 8) (rv_next% base [199]) fb ha.2.1 (by
    change r.get 21 + _ = _
    rw [h21]; rfl)]
  let u := (r.set 29 (Load.ld.extend a.start)).set 22 (Load.ld.extend a.size)
  rw [move,show plus (u.get 21) 24 = ptr (i+1) by
      change plus (r.get 21) 24 = _
      rw [h21,plus_eq,ptr_succ],
    show plus (u.get 22) (u.get 29) = a.start + a.size by
      change plus a.size a.start = _
      rw [plus_eq,BitVec.add_comm]]
  rw [branch .BLTU 15 29 0x14 (rv_next% base [208]) (rv_next% base [202]) (q.x.ult a.start)
    (by change (r.get 15).ult a.start = _; rw [hx])]
  cases h : q.x.ult a.start with
  | true =>
    simp only [future,h,ite_true,Bool.true_or]
    exact ⟨_,rfl,fr,rfl,h28,h30,h31,rfl,rfl⟩
  | false =>
    simp only [future,h,ite_false,Bool.false_or,Bool.false_eq_true]
    rw [show normalizeRegions_at202 = [normalizeRegions_at202[0]] from rfl,
      branch .BLTU 15 22 0x10 (rv_next% base [208]) (rv_next% base [203]) (q.x.ult (a.start + a.size))
        (by change (r.get 15).ult (a.start + a.size) = _; rw [hx])]
    exact ⟨_,rfl,fr,rfl,h28,h30,h31,rfl,rfl⟩

private theorem skip {q : Context} {tag : BitVec 8} {i : Nat} {a : Region} {s : Early.State}
    (hs : tested q tag i a s) (hi : i+1 < q.k) (cap : q.k ≤ 512) :
    ∃ t, Early.run (rv_next% base [203]) s skipBound = some (boundScanPC,t) ∧ seekBound q tag (i+1) t := by
  obtain ⟨r,m⟩ := s
  obtain ⟨fr,h21,h28,h30,h31,_⟩ := hs
  have h10 : r.get 10 = ptr q.k := fr.1.1.2.2.2.2.2.1
  dsimp only at h21 h28 h30 h31
  have step : Early.run (rv_next% base [203]) ⟨r,m⟩ skipBound = Early.run (rv_next% base [206])
      ⟨((r.set 31 (plus (r.get 31) 0xffffffffffffffe8)).set 28 (plus (r.get 28) 24)).set 30
        (plus (r.get 30) 1),m⟩ [skipBound[3]] := by kernel_rfl
  rw [step,h28,h30,h31,left_succ,ptr_add,inc]
  have diff : bcond .BNE (r.get 21) (r.get 10) = true := by
    rw [h21,h10]
    change (!(bcond .BEQ (ptr (i+1)) (ptr q.k))) = true
    rw [ptr_eq _ _ (Nat.le_of_lt hi) cap,decide_eq_false (by omega)]; rfl
  rw [branch .BNE 21 10 0x1fe6 boundScanPC (rv_next% base [207]) true (by exact diff)]
  exact ⟨_,rfl,fr,h21,rfl,rfl,rfl⟩

private def selected (q : Context) (tag : BitVec 8) (i : Nat) (z : Addr) (s : Early.State) :=
  tagged q tag s ∧ s.regs.get 21 = ptr (i+1) ∧ s.regs.get 28 = ptr i + 32 ∧
    s.regs.get 30 = word i ∧ s.regs.get 31 = left q.k i ∧ s.regs.get 29 = z

def selectBound (x : Addr) (a : Region) := normalizeRegions_at208 ++ (if x.ult a.start then [] else normalizeRegions_at209)

private theorem choose {q : Context} {tag : BitVec 8} {i : Nat} {a : Region} {s : Early.State}
    (hs : tested q tag i a s) (ha : future q.x a = true) :
    ∃ t, Early.run (rv_next% base [208]) s (selectBound q.x a) =
      some ((rv_next% base [210]),t) ∧ selected q tag i (endpoint q.x a) t := by
  obtain ⟨r,m⟩ := s
  obtain ⟨fr,h21,h28,h30,h31,h29,h22⟩ := hs
  have hx := fr.1.2.2.1
  dsimp only at hx h29 h22
  rw [selectBound,show normalizeRegions_at208 = [normalizeRegions_at208[0]] from rfl,List.cons_append,List.nil_append,
    branch .BLTU 15 29 6 (rv_next% base [210]) (rv_next% base [209]) (q.x.ult a.start)
      (by rw [bcond,hx,h29])]
  cases h : q.x.ult a.start with
  | true =>
    simp only [endpoint,h,ite_true]
    exact ⟨_,rfl,fr,h21,h28,h30,h31,h29⟩
  | false =>
    have endGt : q.x.ult (a.start + a.size) = true := by simpa only [future,h,Bool.false_or] using ha
    simp only [endpoint,h,endGt,ite_true,ite_false,Bool.false_eq_true]
    have move : Early.run (rv_next% base [209]) ⟨r,m⟩ normalizeRegions_at209 =
        some ((rv_next% base [210]),⟨r.set 29 (mv (r.get 22)),m⟩) := by kernel_rfl
    rw [move,mv_word,h22]
    exact ⟨_,rfl,fr,h21,h28,h30,h31,rfl⟩

private theorem scaleBound {q : Context} {tag : BitVec 8} {i : Nat} {z : Addr} {s : Early.State}
    (hs : selected q tag i z s) (hi : i < q.k) (cap : q.k ≤ 512) :
    ∃ t, Early.run (rv_next% base [211]) s normalizeRegions_at211 = some (boundMinPC,t) ∧ boundInv tag q (i+1) z t := by
  obtain ⟨r,m⟩ := s
  obtain ⟨fr,_,h28,h30,h31,h29⟩ := hs
  have ⟨hr,hm⟩ := Context.frame_eq fr.1
  have h7 := fr.2
  dsimp only at hr hm h7 h28 h29 h30 h31
  have h5 : r.get 5 = 0xaaaaaaaaaaaaaaab := fr.1.1.2.1
  have first : Early.run (rv_next% base [211]) ⟨r,m⟩ normalizeRegions_at211 =
      Early.run (rv_next% base [212]) ⟨r.set 31 (mulHi (r.get 31) (r.get 5)),m⟩ (normalizeRegions_at211.drop 1) := by kernel_rfl
  have eq (y : Addr) :
      let v := (((((q.regs r).set 7 (wide tag)).set 28 (ptr i + 32)).set 29 z).set 30 (word i)).set 31 y
      obligations (fun _ => true) boundMinPC (boundInv tag q (i+1) z) (rv_next% base [212])
        ⟨v,q.mem⟩ (normalizeRegions_at211.drop 1) =
        (q.kept ∧ wide tag = wide tag ∧ ptr i + 32 = ptr (i+1) + 8 ∧ z = z ∧
          plus (plus (plus (widen (word i)) destination) (scaledHi y)) (24+8)
            = ptr q.k + 8) := by dsimp only; kernel_rfl
  have p : ptr i + 32 = ptr (i+1) + 8 := by rw [← ptr_succ,BitVec.add_assoc]; rfl
  specialize eq (mulHi (left q.k i) 0xaaaaaaaaaaaaaaab)
  dsimp only at eq
  rw [hr,set_known r _ _ h7,set_known r _ _ h28,set_known r _ _ h29,set_known r _ _ h30] at eq
  rw [first,hm,h31,h5]
  exact Conditions.sound (Eq.mpr eq ⟨q.kept_ok,rfl,p,rfl,limit_at i q.k hi cap 8⟩)

private def ready (q : Context) (tag : BitVec 8) (z : Addr) :=
  preparedFor q.k q.mem q.n q.x q.top z (wide tag)

private theorem done {q : Context} {tag : BitVec 8} {z : Addr} {s : Early.State}
    (h : tagged q tag s) (hz : s.regs.get 29 = z) : ready q tag z s :=
  ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,hz,h.2,h.1.2.2.2.2⟩

private theorem hit {q : Context} {i : Nat} {tag : BitVec 8} {z : Addr} {s : Early.State}
    (hs : selected q tag i z s) (hi : i < q.k) (cap : q.k ≤ 512)
    (tail : List Region) (rows : Rows q.dst (i+1) tail) (len : i + 1 + tail.length = q.k) :
    ∃ t, Early.run (rv_next% base [210]) s
        (normalizeRegions_at210 ++ ((if tail.isEmpty then [] else normalizeRegions_at211) ++ (boundFold q.x tag).trace z tail)) =
        some (emit,t) ∧ ready q tag (tail.foldl (boundFold q.x tag).update z) t := by
  obtain ⟨r,m⟩ := s
  have h10 : r.get 10 = ptr q.k := hs.1.1.1.2.2.2.2.2.1
  have h21 : r.get 21 = ptr (i+1) := hs.2.1
  rw [show normalizeRegions_at210 = [normalizeRegions_at210[0]] from rfl,List.cons_append,List.nil_append,
    branch .BEQ 21 10 0x70 emit (rv_next% base [211]) (decide (i+1=q.k))
      (by rw [h21,h10,ptr_eq _ _ hi cap])]
  simp only [decide_eq_true_eq]
  cases tail with
  | nil =>
    rw [ite_eq_left (by simpa using len)]
    exact ⟨_,rfl,done hs.1 hs.2.2.2.2.2⟩
  | cons b rest =>
    simp only [List.length_cons] at len
    rw [ite_eq_right (by omega)]
    obtain ⟨u,h,hu⟩ := scaleBound hs hi cap
    refine chain h ?_
    have tailRun := Fold.execute (boundStep q tag) cap (rs := b :: rest) rows len hu
    rw [Fold.pc,ite_eq_right (by omega)] at tailRun
    obtain ⟨t,run,ht⟩ := tailRun
    exact ⟨t,run,done ⟨ht.1,ht.2.1⟩ ht.2.2.2.1⟩

def boundTrace (x : Addr) (tag : BitVec 8) : List Region → List Site
  | [] => []
  | a :: rest =>
    probeBound x a ++
      if future x a then
        selectBound x a ++
          (normalizeRegions_at210 ++ ((if rest.isEmpty then [] else normalizeRegions_at211) ++ (boundFold x tag).trace (endpoint x a) rest))
      else skipBound ++ boundTrace x tag rest

def boundResult (x : Addr) : List Region → Addr
  | [] => BitVec.allOnes 64
  | a :: rest =>
    if future x a then rest.foldl (boundFold x 0).update (endpoint x a)
    else boundResult x rest

private theorem seek {q : Context} {tag : BitVec 8} {i : Nat} {rs : List Region} {s : Early.State}
    (hs : seekBound q tag i s) (rows : Rows q.dst i rs) (len : i + rs.length = q.k)
    (cap : q.k ≤ 512) (has : rs.any (future q.x) = true) :
    ∃ t, Early.run boundScanPC s (boundTrace q.x tag rs) =
      some (emit,t) ∧ ready q tag (boundResult q.x rs) t := by
  induction rs generalizing s i with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := rows
    simp only [List.length_cons] at len
    have hi : i < q.k := by omega
    obtain ⟨u,h,hu⟩ := probe q tag i a (by omega) ha hs
    rw [boundTrace,boundResult]
    refine chain h ?_
    cases hh : future q.x a with
    | true =>
      simp only [ite_true]
      obtain ⟨v,hv,st⟩ := choose hu hh
      exact chain hv (hit st hi cap rest hr (by omega))
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      simp only [List.any_cons,hh,Bool.false_or] at has
      have pos : 0 < rest.length := by
        cases rest with
        | nil => contradiction
        | cons => simp
      obtain ⟨v,hv,st⟩ := skip hu (by omega) cap
      exact chain hv (ih st hr (by omega) has)

def boundCode (x : Addr) (tag : BitVec 8) (rs : List Region) := normalizeRegions_at193.take 4 ++ boundTrace x tag rs

theorem boundSearch (q : Context) (tag : BitVec 8) (rs : List Region) (rows : Rows q.dst 0 rs)
    (len : rs.length = q.k) (cap : q.k ≤ 512) (has : rs.any (future q.x) = true)
    {s : Early.State} (hs : tagged q tag s) :
    ∃ t, Early.run boundPC s (boundCode q.x tag rs) = some (emit,t) ∧
      preparedFor q.k q.mem q.n q.x q.top (boundResult q.x rs) (wide tag) t := by
  obtain ⟨r,m⟩ := s
  have ⟨hr,hm⟩ := Context.frame_eq hs.1
  have h7 := hs.2
  dsimp only at hr hm h7
  have e : obligations (fun _ => true) boundScanPC (seekBound q tag 0) boundPC
      ⟨(q.regs r).set 7 (wide tag),q.mem⟩ (normalizeRegions_at193.take 4) =
      ((q.kept ∧ wide tag = wide tag) ∧ mv destination = ptr 0 ∧
        mv (destination + 32) = ptr 0 + 32 ∧ (0 : Addr) = word 0 ∧
        mv (word ((q.k-1)*24)) = left q.k 0) := by kernel_rfl
  rw [hr,set_known r _ _ h7,mv_word,mv_word,left_zero,mv_word] at e
  obtain ⟨u,run,st⟩ := Conditions.sound (Eq.mpr e ⟨⟨q.kept_ok,rfl⟩,rfl,rfl,rfl,rfl⟩)
  rw [hm]
  exact chain run (seek st rows (by omega) cap has)

end Search
end M0.Runtime.Geometry.Normalize
