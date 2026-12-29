import M0.Runtime.Geometry.Compact.Steps

/-! In-place compaction. The output cursor never overtakes the input
cursor. After each iteration the committed prior, the unread input and
the count at offset 0x3000 are intact. -/
namespace M0.Runtime.Geometry.Normalize.Compact
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

private theorem transferRow {xs out : Bytes} {x : Region} {a : Nat}
    (h : x.atOffset xs a) (keep : ∀ i, a ≤ i → i < a+24 → out i = xs i) :
    x.atOffset out a := by
  exact ⟨(read_congr fun i lo hi => keep i lo (by omega)).trans h.1,
    (read_congr fun i lo hi => keep i (by omega) (by omega)).trans h.2.1,
    (keep _ (by omega) (by omega)).trans h.2.2⟩

private theorem transferTail {xs out : Bytes} {rs : List Region} {j : Nat}
    (h : Search.Rows xs j rs) (keep : ∀ a, j*24 ≤ a → out a = xs a) :
    Search.Rows out j rs := by
  rw [rowsAt_iff] at h ⊢
  exact fun i hi => transferRow (h i hi) (fun a ha _ => keep a (by omega))

private theorem Scan.preserved {r q : RegMap} {n j k l : Nat} (h : Scan r n j k)
    (used : q.get 13 = word (l+1))
    (keep : ∀ a : Reg, a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≠ 13 → q.get a = r.get a) :
    Scan q n j l := by
  constructor
  all_goals try exact used
  all_goals rw [keep _ (by decide) (by decide) (by decide) (by decide)]
  all_goals first | exact h.stack | exact h.output | exact h.index | exact h.addr
                  | exact h.src | exact h.buffer | exact h.bound | exact h.limit
                  | exact h.capacity | exact h.last

private def nextRow (x y : Region) := if y.tag = x.tag then unionRow x y else y
private def nextIndex (x y : Region) (k : Nat) := if y.tag = x.tag then k else k+1

private theorem visitOne {r : RegMap} {n j k : Nat} {x y : Region} {xs : Bytes} (dst : Bytes)
    (s : Scan r n j k) (len : r.get 11 = word n) (space : k < j) (more : j < n) (hi : n ≤ 512)
    (left : x.atOffset xs (k*24)) (right : y.atOffset xs (j*24)) :
    ∃ q out, Early.run loopPC ⟨r,work xs dst⟩ (visit x.tag y.tag) =
        some (resume r,⟨q,work out dst⟩) ∧
      Scan q n j (nextIndex x y k) ∧ (nextRow x y).atOffset out (nextIndex x y k * 24) ∧
      ∀ a, a < nextIndex x y k * 24 ∨ (j+1) * 24 ≤ a → out a = xs a := by
  let i : Fin 512 := ⟨k,by omega⟩
  let u : Fin 512 := ⟨j,by omega⟩
  obtain ⟨v,run,h,p⟩ := locate (i := i) (j := u) (work xs dst) s len more hi
  have pc : resume v = resume r := by rw [resume,resume,h.last,s.last,h.index,s.index]
  unfold visit nextRow nextIndex
  split
  · rename_i same
    obtain ⟨⟨q,hr,hq⟩,row,keep⟩ := combine p xs dst left right same.symm
    rw [pc] at hr
    refine ⟨q,_,run_chain run hr,h.preserved ((hq 13 (by decide) (by decide)).trans h.used)
      (fun a h5 h6 _ _ => hq a h5 h6),row,?_⟩
    intro a ha
    exact keep a (by dsimp only [i]; omega)
  · rename_i diff
    let l : Fin 512 := ⟨k+1,by omega⟩
    obtain ⟨⟨q,hr,used,hq⟩,row,keep⟩ := distinct (k := l) xs dst p rfl space h.limit h.used left right diff
    rw [pc] at hr
    refine ⟨q,_,run_chain run hr,h.preserved used hq,row,?_⟩
    intro a ha
    exact keep a (by dsimp only [l,u]; omega)

private theorem lastRow {r : RegMap} {n j k : Nat} {x : Region} {xs : Bytes} (dst : Bytes)
    (s : Scan r n j k) (hk : k < 512) (row : x.atOffset xs (k*24)) :
    ∃ t, Early.run donePC ⟨r,work xs dst⟩ normalizeRegions_at299 = some (Copy.entry,t) ∧
      Result xs dst k [x] t := by
  obtain ⟨t,run,ok,mem⟩ := storeCount xs dst s
  have keep : ∀ a, a < 0x3000 → count xs (k+1) a = xs a := by
    intro a ha
    rw [count,write,ite_eq_right (by omega)]
  exact ⟨t,run,ok,_,mem,readBack ..,⟨transferRow row (fun a _ ha => keep a (by omega)),trivial⟩,
    fun a ha => keep a (by omega)⟩

private theorem commit {x y : Region} {xs out dst : Bytes} {k : Nat} {ys : List Region}
    {t : Early.State} (left : x.atOffset xs (k*24))
    (keep : ∀ a, a < nextIndex x y k * 24 → out a = xs a)
    (res : Result out dst (nextIndex x y k) (squash (nextRow x y) ys) t) :
    Result xs dst k (squash x (y :: ys)) t := by
  obtain ⟨ok,z,mem,len,rows,prior⟩ := res
  have old : ∀ a, a < nextIndex x y k * 24 → z a = xs a :=
    fun a ha => (prior a ha).trans (keep a ha)
  refine ⟨ok,z,mem,?_⟩
  simp only [nextIndex,nextRow] at len rows old
  rw [squash]
  split
  · rename_i eq
    simp only [eq,ite_true] at len rows old
    exact ⟨len,rows,old⟩
  · rename_i ne
    simp only [ne,ite_false] at len rows old
    rw [List.length_cons,show k + ((squash y ys).length+1) = k+1 + (squash y ys).length by omega]
    exact ⟨len,⟨transferRow left (fun a _ ha => old a (by omega)),rows⟩,
      fun a ha => old a (by omega)⟩

private theorem loop {n : Nat} (dst : Bytes) (hi : n ≤ 512)
    {x y : Region} {ys : List Region} {r : RegMap} {xs : Bytes} {j k : Nat}
    (s : Scan r n j k) (len : r.get 11 = word n) (space : k < j)
    (bound : j+1+ys.length = n) (counted : read xs 0x3000 8 = word n)
    (left : x.atOffset xs (k*24)) (tail : Search.Rows xs j (y :: ys)) :
    ∃ t, Early.run loopPC ⟨r,work xs dst⟩ (visit x.tag y.tag ++ tailSites y.tag ys) =
      some (Copy.entry,t) ∧ Result xs dst k (squash x (y :: ys)) t := by
  induction ys generalizing r xs j k x y with
  | _ =>
    obtain ⟨right,rest⟩ := tail
    obtain ⟨q,out,run,scan,row,keep⟩ := visitOne dst s len space (by omega) hi left right
    have gap : nextIndex x y k < j+1 := by unfold nextIndex; split <;> omega
    refine chain run ?_
    have ht : (nextRow x y).tag = y.tag := by
      unfold nextRow
      split
      · next h => exact h.symm
      rfl
    have stop : resume r = if j+1 = n then donePC else advancePC := by
      rw [resume,s.last,s.index]
      have test : (word (n-1) == word j) = true ↔ j+1 = n := by
        rw [beq_iff_eq]
        constructor
        · intro he
          have eq := congrArg BitVec.toNat he
          rw [word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
          omega
        intro he
        rw [show n-1 = j by omega]
      by_cases h : j+1 = n
      · rw [ite_eq_left (test.mpr h),ite_eq_left h]; rfl
      rw [ite_eq_right (mt test.mp h),ite_eq_right h]; rfl
    rw [stop]
    have add := fun {ys t} => commit (ys := ys) (y := y) (dst := dst) (t := t) left
      (fun a ha => keep a (.inl ha))
    first
    | rw [ite_eq_left (by simp only [List.length_nil] at bound; omega),tailSites]
      obtain ⟨t,hr,res⟩ := lastRow dst scan (by omega) row
      exact ⟨t,hr,add (ys := []) res⟩
    | rename_i z zs ih
      simp only [List.length_cons] at bound
      rw [ite_eq_right (by omega),tailSites]
      have len' : read out 0x3000 8 = word n :=
        (read_congr (fun a ha _ => keep a (.inr (by omega)))).trans counted
      obtain ⟨u,hr,s',len''⟩ := advance dst scan len' hi
      obtain ⟨t,ht',res⟩ := ih s' len'' gap (by omega) len' row
        (transferTail rest (fun a ha => keep a (.inr ha)))
      rw [ht] at ht'
      exact ⟨t,run_chain hr ht',add res⟩

/-- From the size guard to the final copy, for any encoded table. The
last index is live only on the path with at least two input rows. -/
theorem finish {r : RegMap} {xs dst : Bytes} {rs : List Region} (start : Start r rs.length)
    (last : 2 ≤ rs.length → r.get 28 = word (rs.length-1))
    (enc : encodes xs rs) (hi : rs.length ≤ 512) :
    ∃ t out, Early.run exit ⟨r,work xs dst⟩ (sites rs) = some (Copy.entry,t) ∧
      Merge.check t.regs = true ∧ t.mem = work out dst ∧ encodes out (compact rs) := by
  match rs with
  | [] =>
    obtain ⟨t,hr,ok,mem⟩ := finishShort (dst := dst) false start enc.1
    exact ⟨t,xs,hr,ok,mem,enc⟩
  | [x] =>
    obtain ⟨t,hr,ok,mem⟩ := finishShort (dst := dst) true start enc.1
    exact ⟨t,xs,hr,ok,mem,enc⟩
  | x :: y :: ys =>
    obtain ⟨len,left,tail⟩ := encoded_iff.mp enc
    have lo : 2 ≤ (x :: y :: ys).length := by simp
    obtain ⟨q,hr,scan,hq⟩ := first (work xs dst) start (last lo) lo hi
    obtain ⟨t,ht,ok,out,mem,count,rows,_⟩ := loop (x := x) (y := y) (ys := ys) dst hi scan hq
      (by decide) (by simp only [List.length_cons]; omega) len left tail
    rw [Nat.zero_add] at count
    exact ⟨t,out,run_chain hr ht,ok,mem,encoded_iff.mpr ⟨count,rows⟩⟩

theorem fromStage {k : Nat} {s : Early.State} {xs dst : Bytes} {rs : List Region} {x h : Addr}
    (hs : stageFor k (work xs dst) (word rs.length) x h s)
    (last : s.regs.get 28 = word (rs.length-1))
    (enc : encodes xs rs) (hi : rs.length ≤ 512) :
    ∃ t out, Early.run exit s (sites rs) = some (Copy.entry,t) ∧
      Merge.check t.regs = true ∧ t.mem = work out dst ∧ encodes out (compact rs) := by
  obtain ⟨r,m⟩ := s
  obtain ⟨⟨h2,_,_,h8,_,_,h12,_,_,_,_,h19,_⟩,h11,_,_,hm⟩ := hs
  change m = _ at hm
  subst m
  exact finish ⟨h2,h8,h11,h12,h19⟩ (fun _ => last) enc hi

end M0.Runtime.Geometry.Normalize.Compact
