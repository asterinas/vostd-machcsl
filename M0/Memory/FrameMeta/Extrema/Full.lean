import M0.Memory.FrameMeta.Extrema.Setup

/-! Both searches, seed loads, optional loops and the transition between
passes. The schedule depends on tags and length, never on concrete addresses. -/
namespace M0.FrameMeta.Extrema
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize M0.Runtime
open M0.FrameMeta.Sites

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {a : Pass} {i n : Nat} {r : RegMap} {m : Memory} {bank : RamBank}
    {head xs : List Region} {x : Region}

private theorem split (rows : Rows bank m (cursor i) (head ++ xs)) :
    Rows bank m (cursor i) head ∧ Rows bank m (cursor (i+head.length)) xs := by
  induction head generalizing i with
  | nil => exact ⟨trivial,rows⟩
  | cons y ys ih =>
    obtain ⟨left,right⟩ := ih (i := i+1) (by rw [cursor_succ]; exact rows.2)
    rw [cursor_succ] at left
    rw [List.length_cons,show i+(ys.length+1) = i+1+ys.length by omega]
    exact ⟨⟨rows.1,left⟩,right⟩

def Pass.rest (a : Pass) (xs : List Region) :=
  if xs.isEmpty then [] else a.setup ++ a.code.trace xs

def Pass.path (a : Pass) (head : List Region) (x : Region) (xs : List Region) :=
  a.skips head.length ++ (a.hit x.tag ++ (a.first ++ a.rest xs))

private theorem tailRun (v : Seeded a r i (i+1+xs.length) x)
    (fits : i+1+xs.length ≤ 512) (rows : Rows bank m (cursor (i+1)) xs)
    (bounds : Bounds x.start.toNat x.stop xs) :
    ∃ q, q.get 10 = x.start ∧
      (match a with
       | .low => Seek .high ((((q.set 14 0).set 13 0).set 16 6).set 17 0x4b)
           0 (i+1+xs.length) x.start.toNat
       | .high => q.get 18 = BitVec.ofNat 64 (upper x.stop xs)) ∧
      Early.run (if decide (i+1 < i+1+xs.length) then a.initPC else a.finish)
        ⟨r,m⟩ (a.rest xs) bank = some (a.finish,⟨q,m⟩) := by
  cases xs with
  | nil =>
    refine ⟨r,v.2.2.2.2.2.1,?_,by rw [ite_eq_right (by simp)]; rfl⟩
    cases a with
    | low => exact ⟨v.1,v.2.1,rfl,rfl,by change r.get 10 = _; simpa using v.2.2.2.2.2.1,v.2.2.2.2.2.2,rfl,rfl⟩
    | high => exact v.2.2.2.2.2.2
  | cons y ys =>
    obtain ⟨s,live,init⟩ := prepare v fits m bank
    obtain ⟨q,sub,_,out,loop⟩ := run (linked a) bounds (by simp) (cursorRange fits) rows live
    have path := run_chain init loop
    have lo : q.get 10 = x.start := by simpa using out.1
    refine ⟨q,lo,?_,?_⟩
    · cases a with
      | high => exact out.2.2.2.2.2
      | low =>
        have keep (j : Reg) (ok : keeps j (setupMin ++ Pass.low.code.sites) = true) :
            q.get j = r.get j := by
          refine run_preserves (k := j) ?_ path
          exact List.all_eq_true.mpr fun z hz => List.all_eq_true.mp ok z
            (List.mem_append.mpr ((List.mem_append.mp hz).imp id (@sub z)))
        exact ⟨(keep 8 (by decide +kernel)).trans v.1,(keep 11 (by decide +kernel)).trans v.2.1,
          rfl,rfl,by change q.get 10 = _; simpa using lo,(keep 12 (by decide +kernel)).trans v.2.2.2.2.2.2,rfl,rfl⟩
    · rw [ite_eq_left (decide_eq_true (by simp))]
      exact path

private def restartRegs (q : RegMap) :=
  (((q.set 14 0).set 13 0).set 16 6).set 17 0x4b

theorem pass (v : Seek a r 0 (head.length+1+xs.length) x.start.toNat)
    (skip : ∀ y ∈ head, tracked y.tag = false) (ok : tracked x.tag = true)
    (fits : head.length+1+xs.length ≤ 512) (rows : Rows bank m (cursor 0) (head ++ x::xs))
    (bounds : Bounds x.start.toNat x.stop xs) :
    ∃ q, q.get 10 = x.start ∧
      (match a with
       | .low => Seek .high (restartRegs q) 0 (head.length+1+xs.length) x.start.toNat
       | .high => q.get 18 = BitVec.ofNat 64 (upper x.stop xs)) ∧
      Early.run a.search ⟨r,m⟩ (a.path head x xs) bank = some (a.finish,⟨q,m⟩) := by
  obtain ⟨pre,row,rest⟩ := split rows
  rw [Nat.zero_add] at row rest
  obtain ⟨t,seek,p⟩ := skipMany v pre skip (by omega) fits
  rw [Nat.zero_add] at seek
  obtain ⟨s,seek',pos,f⟩ := hit seek row ok
  obtain ⟨u,seed,g⟩ := first seek' pos row (by omega) fits
  obtain ⟨q,lo,done,h⟩ := tailRun seed fits (by rw [cursor_succ]; exact rest) bounds
  exact ⟨q,lo,done,run_chain p (run_chain f (run_chain g h))⟩

def path (head : List Region) (x : Region) (xs : List Region) :=
  Pass.low.path head x xs ++ (restart ++ Pass.high.path head x xs)

theorem full (v : Seek .low r 0 (head.length+1+xs.length) x.start.toNat)
    (skip : ∀ y ∈ head, tracked y.tag = false) (ok : tracked x.tag = true)
    (fits : head.length+1+xs.length ≤ 512) (rows : Rows bank m (cursor 0) (head ++ x::xs))
    (bounds : Bounds x.start.toNat x.stop xs) :
    ∃ q, q.get 10 = x.start ∧ q.get 18 = BitVec.ofNat 64 (upper x.stop xs) ∧
      Early.run Pass.low.search ⟨r,m⟩ (path head x xs) bank = some (Pass.high.finish,⟨q,m⟩) := by
  obtain ⟨s,_,ready,left⟩ := pass v skip ok fits rows bounds
  have reset : Early.run Pass.low.finish ⟨s,m⟩ restart bank =
      some (Pass.high.search,⟨restartRegs s,m⟩) := by kernel_rfl
  obtain ⟨q,lo,hi,right⟩ := pass (a := .high) ready skip ok fits rows bounds
  exact ⟨q,lo,hi,run_chain left (run_chain reset right)⟩

end M0.FrameMeta.Extrema
