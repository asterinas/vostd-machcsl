import M0.Memory.FrameMeta.Extrema.Link
import M0.Runtime.Early.EarlyPreserve

/-! The first tracked record seeds each pass. A skipped record advances
both the byte offset and the record index. Exhaustion goes to the error
block and never reads a record beyond the table. -/
namespace M0.FrameMeta.Extrema
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize M0.Runtime
open M0.FrameMeta.Sites

set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

def offset (i : Nat) : PAddr := BitVec.ofNat 64 (24 * i)
def cursor (i : Nat) := KA.earlyInfo + 0x48 + offset i
theorem cursor_succ (i : Nat) : cursor (i+1) = cursor i + 24 := by
  simp only [cursor,offset,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  rfl


variable {a : Pass} {i n lo : Nat} {r : RegMap} {m : Memory} {bank : RamBank}
    {xs : List Region} {x : Region}

theorem cursorRange (fits : i + xs.length ≤ 512) :
    (cursor i).toNat + 24*xs.length < 2^64 := by
  have start : (KA.earlyInfo+0x48).toNat + 24 * 512 < 2^64 := by decide +kernel
  rw [cursor,offset,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega


def Pass.search : Pass → PAddr | .low => (rv_pc% KA.frameMeta [33]) | .high => (rv_pc% KA.frameMeta [53])
def Pass.exhausted : Pass → PAddr | .low => (rv_pc% KA.frameMeta [42]) | .high => (rv_pc% KA.frameMeta [62])
def Pass.found : Pass → PAddr | .low => (rv_pc% KA.frameMeta [46]) | .high => (rv_pc% KA.frameMeta [66])
def Pass.initPC : Pass → PAddr | .low => (rv_pc% KA.frameMeta [354]) | .high => (rv_pc% KA.frameMeta [386])
def Pass.fetch : Pass → List Site | .low => testMin | .high => testMax
def Pass.skip : Pass → List Site | .low => skipMin | .high => skipMax
def Pass.first : Pass → List Site | .low => firstMin | .high => firstMax
def Pass.setup : Pass → List Site | .low => setupMin | .high => setupMax
def Pass.hit (a : Pass) (t : BitVec 8) :=
  if large t then a.fetch else a.fetch ++ a.skip.take 3

def Seek (a : Pass) (r : RegMap) (i n lo : Nat) : Prop :=
  r.get 8 = KA.earlyInfo ∧ r.get 11 = offset n ∧ r.get 13 = BitVec.ofNat 64 i ∧
  r.get 14 = offset i ∧
  match a with
  | .low => r.get 10 = 6 ∧ r.get 12 = 0x4b
  | .high => r.get 10 = BitVec.ofNat 64 lo ∧ r.get 12 = offset n - 24 ∧
      r.get 16 = 6 ∧ r.get 17 = 0x4b

def query (a : Pass) (r : RegMap) (i : Nat) (t : BitVec 8) :=
  (r.set 15 (KA.earlyInfo + offset i)).set (if a = .low then 16 else 5) (BitVec.setWidth 64 t)

private theorem probe (v : Seek a r i n lo) (row : Row bank m (cursor i) x) :
    Early.run a.search ⟨r,m⟩ a.fetch bank =
      some ((if large x.tag then a.found else a.search+12),⟨query a r i x.tag,m⟩) := by
  let q := r.set 15 (KA.earlyInfo + offset i)
  have pos : applyWord (· + ·) (r.get 8) (r.get 14) = KA.earlyInfo + offset i := by
    rw [applyWord_eq,v.1,v.2.2.2.1]
  have addr : effective q 15 0x48 = cursor i := by
    change KA.earlyInfo + offset i + (0x48 : PAddr) = _
    rw [cursor,BitVec.add_assoc,BitVec.add_comm (offset i),← BitVec.add_assoc]
  cases a with
  | low =>
    change Early.run (rv_pc% KA.frameMeta [34]) ⟨r.set 15 (applyWord (· + ·) (r.get 8) (r.get 14)),m⟩
      (testMin.drop 1) bank = _
    rw [pos]
    change Early.run _ ⟨q,m⟩ [testMin[1],testMin[2]] bank = _
    rw [readAt .lbu 16 15 0x48 (cursor i) (rv_pc% KA.frameMeta [35]) row.tag addr]
    exact branch .BLTU 10 16 0x28 _ _ _
      (by change bcond .BLTU (r.get 10) _ = _; rw [v.2.2.2.2.1]; rfl)
  | high =>
    change Early.run (rv_pc% KA.frameMeta [54]) ⟨r.set 15 (applyWord (· + ·) (r.get 8) (r.get 14)),m⟩
      (testMax.drop 1) bank = _
    rw [pos]
    change Early.run _ ⟨q,m⟩ [testMax[1],testMax[2]] bank = _
    rw [readAt .lbu 5 15 0x48 (cursor i) (rv_pc% KA.frameMeta [55]) row.tag addr]
    exact branch .BLTU 16 5 0x28 _ _ _
      (by change bcond .BLTU (r.get 16) _ = _; rw [v.2.2.2.2.2.2.1]; rfl)

def screened (a : Pass) (r : RegMap) (i : Nat) (t : BitVec 8) :=
  let tmp := if a = .low then 16 else 5
  ((query a r i t).set tmp (shifted t)).set tmp (bit t)

private theorem screen (v : Seek a r i n lo) (t : BitVec 8) (m : Memory) (bank : RamBank) :
    Early.run (a.search+12) ⟨query a r i t,m⟩ (a.skip.take 3) bank =
      some ((if bcond .BEQ (bit t) 0 then a.found else a.search+24),⟨screened a r i t,m⟩) := by
  cases a with
  | low =>
    let u := r.get 12 >>> Sail.BitVec.extractLsb (BitVec.setWidth 64 t) 5 0
    change Early.run (rv_pc% KA.frameMeta [38])
      ⟨((query .low r i t).set 16 u).set 16 (applyWord (· &&& ·) u 1),m⟩ [skipMin[2]] bank = _
    unfold u
    rw [v.2.2.2.2.2]
    exact branch .BEQ 16 0 0x1c _ _ _ rfl
  | high =>
    let u := r.get 17 >>> Sail.BitVec.extractLsb (BitVec.setWidth 64 t) 5 0
    change Early.run (rv_pc% KA.frameMeta [58])
      ⟨((query .high r i t).set 5 u).set 5 (applyWord (· &&& ·) u 1),m⟩ [skipMax[2]] bank = _
    unfold u
    rw [v.2.2.2.2.2.2.2]
    exact branch .BEQ 5 0 0x1c _ _ _ rfl

private theorem mask_eq (t : BitVec 8) :
    tracked t = (large t || bcond .BEQ (bit t) 0) := by
  rw [filter,bcond,bcond]
  simp [bne]

theorem hit (v : Seek a r i n lo) (row : Row bank m (cursor i) x)
    (ok : tracked x.tag = true) :
    ∃ q, Seek a q i n lo ∧ q.get 15 = KA.earlyInfo + offset i ∧
      Early.run a.search ⟨r,m⟩ (a.hit x.tag) bank = some (a.found,⟨q,m⟩) := by
  have step := probe v row
  rw [mask_eq] at ok
  unfold Pass.hit
  cases h : large x.tag <;> rw [h] at step ok
  · have yes : bcond .BEQ (bit x.tag) 0 = true := ok
    have last := screen v x.tag m bank
    rw [yes] at last
    refine ⟨screened a r i x.tag,?_,?_,run_chain step last⟩ <;> cases a
    all_goals first | exact v | rfl
  · refine ⟨query a r i x.tag,?_,?_,step⟩ <;> cases a
    all_goals first | exact v | rfl

private theorem increment (v : Seek a r i n lo) (m : Memory) (bank : RamBank) :
    ∃ q, Seek a q (i+1) n lo ∧
      Early.run (a.search+24) ⟨r,m⟩ (a.skip.drop 3) bank =
        some ((if offset n != offset (i+1) then a.search else a.exhausted),⟨q,m⟩) := by
  let q := (r.set 14 (offset (i+1))).set 13 (BitVec.ofNat 64 (i+1))
  have reg : q.get 11 = offset n := v.2.1
  have cond : bcond .BNE (q.get 11) (q.get 14) = (offset n != offset (i+1)) := by
    rw [reg]; rfl
  have off : applyWord (· + ·) (r.get 14) 24 = offset (i+1) := by
    rw [applyWord_eq,v.2.2.2.1,offset,offset,Nat.mul_succ,BitVec.ofNat_add]
    rfl
  have idx : applyWord (· + ·) (r.get 13) 1 = BitVec.ofNat 64 (i+1) := by
    rw [applyWord_eq,v.2.2.1,BitVec.ofNat_add]; rfl
  refine ⟨q,⟨v.1,v.2.1,rfl,rfl,?_⟩,?_⟩
  · cases a <;> exact v.2.2.2.2
  let t := (r.set 14 (applyWord (· + ·) (r.get 14) 24)).set 13 (applyWord (· + ·) (r.get 13) 1)
  have eq : t = q := by unfold t; rw [off,idx]
  cases a with
  | low =>
    have exec : Early.run (Pass.low.search+24) ⟨r,m⟩ (Pass.low.skip.drop 3) bank =
        Early.run (rv_pc% KA.frameMeta [41]) ⟨t,m⟩ [skipMin[5]] bank := by unfold t; kernel_rfl
    rw [exec]
    rw [eq]
    exact branch .BNE 11 14 0x1fe4 _ _ _ cond
  | high =>
    have exec : Early.run (Pass.high.search+24) ⟨r,m⟩ (Pass.high.skip.drop 3) bank =
        Early.run (rv_pc% KA.frameMeta [61]) ⟨t,m⟩ [skipMax[5]] bank := by unfold t; kernel_rfl
    rw [exec]
    rw [eq]
    exact branch .BNE 11 14 0x1fe4 _ _ _ cond

theorem miss (v : Seek a r i n lo) (row : Row bank m (cursor i) x)
    (no : tracked x.tag = false) :
    ∃ q, Seek a q (i+1) n lo ∧
      Early.run a.search ⟨r,m⟩ (a.fetch ++ a.skip) bank =
        some ((if offset n != offset (i+1) then a.search else a.exhausted),⟨q,m⟩) := by
  have step := probe v row
  have test := screen v x.tag m bank
  rw [mask_eq,Bool.or_eq_false_iff] at no
  rw [ite_eq_right (by simp [no.1])] at step
  rw [no.2,ite_eq_right (by decide)] at test
  have keep : Seek a (screened a r i x.tag) i n lo := by cases a <;> exact v
  obtain ⟨q,live,inc⟩ := increment keep m bank
  refine ⟨q,live,?_⟩
  apply run_chain step
  have path := run_chain test inc
  rw [List.take_append_drop] at path
  exact path

def Pass.skips (a : Pass) (n : Nat) : List Site :=
  (List.replicate n (a.fetch ++ a.skip)).flatten

private theorem offset_val (le : i ≤ 512) : (offset i).toNat = 24 * i :=
  (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 24 le) (by decide)))

theorem offset_distinct (lt : i < n) (fits : n ≤ 512) : (offset n != offset i) = true :=
  bne_iff_ne.mpr fun h => Nat.ne_of_gt (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 24))
    ((offset_val fits).symm.trans ((congrArg BitVec.toNat h).trans
      (offset_val (Nat.le_trans (Nat.le_of_lt lt) fits))))

theorem skipMany (v : Seek a r i n lo) (rows : Rows bank m (cursor i) xs)
    (no : ∀ y ∈ xs, tracked y.tag = false) (lt : i + xs.length < n) (fits : n ≤ 512) :
    ∃ q, Seek a q (i + xs.length) n lo ∧
      Early.run a.search ⟨r,m⟩ (a.skips xs.length) bank = some (a.search,⟨q,m⟩) := by
  induction xs generalizing r i with
  | nil => exact ⟨r,v,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at lt ⊢
    obtain ⟨q,live,step⟩ := miss (x := x) v rows.1 (no x List.mem_cons_self)
    rw [offset_distinct (i := i+1) (by omega) fits,ite_eq_left rfl] at step
    obtain ⟨t,done,run⟩ := ih live (by rw [cursor_succ]; exact rows.2)
      (fun y h => no y (List.mem_cons_of_mem _ h)) (by omega)
    rw [show i + (xs.length+1) = i+1+xs.length by omega]
    exact ⟨t,done,run_chain step run⟩

theorem exhausted (v : Seek a r i n lo) (rows : Rows bank m (cursor i) xs)
    (no : ∀ y ∈ xs, tracked y.tag = false) (eq : i + xs.length = n) (fits : n ≤ 512)
    (ne : xs ≠ []) :
    ∃ q, Early.run a.search ⟨r,m⟩ (a.skips xs.length) bank = some (a.exhausted,⟨q,m⟩) := by
  induction xs generalizing r i with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.length_cons] at eq ⊢
    obtain ⟨q,live,step⟩ := miss (x := x) v rows.1 (no x List.mem_cons_self)
    by_cases last : xs = []
    · subst xs
      rw [← eq,show i + (([] : List Region).length + 1) = i+1 from rfl,bne_self_eq_false,ite_eq_right (by decide)] at step
      exact ⟨q,by simpa only [Pass.skips,List.length_nil,List.replicate_succ,List.replicate_zero,List.flatten_cons,List.flatten_nil,List.append_nil] using step⟩
    have := List.length_pos_iff.mpr last
    rw [offset_distinct (i := i+1) (by omega) fits,ite_eq_left rfl] at step
    obtain ⟨t,run⟩ := ih live (by rw [cursor_succ]; exact rows.2)
      (fun y h => no y (List.mem_cons_of_mem _ h)) (by omega) last
    exact ⟨t,run_chain step run⟩

end M0.FrameMeta.Extrema
