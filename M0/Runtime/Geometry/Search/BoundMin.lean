import M0.Code.Advance
import M0.Runtime.Geometry.Search.Scan

/-! Visit the remaining endpoints. A fully visited span contributes the
all-ones sentinel. A candidate equal to the sentinel is harmless because
the loop already carries a strictly future endpoint. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

def endpoint (x : Addr) (a : Region) : Addr :=
  if x.ult a.start then a.start
  else if x.ult (a.start + a.size) then a.start + a.size else BitVec.allOnes 64

def past (x : Addr) (a : Region) := !(x.ult a.start)

private def select (past keep : Bool) :=
  let compare := if past then normalizeRegions_at237 else normalizeRegions_at230
  let move := if keep then [] else (if past then [] else normalizeRegions_at236) ++ normalizeRegions_at244
  compare ++ (move ++ normalizeRegions_at223)

def boundInv (tag : BitVec 8) (q : Context) (i : Nat) (acc : Addr) (s : Early.State) : Prop :=
  q.frame s ∧ s.regs.get 7 = wide tag ∧ s.regs.get 28 = ptr i + 8 ∧
    s.regs.get 29 = acc ∧ s.regs.get 30 = ptr q.k + 8

def boundFold (x : Addr) (tag : BitVec 8) : Fold Addr where
  test := boundMinPC
  stop := emit
  update acc a := if acc.ult (endpoint x a) then acc else endpoint x a
  ops acc a := normalizeRegions_at225 ++ select (past x a) (acc.ult (endpoint x a))
  invariant := boundInv tag

private def mask (x : Addr) (a : Region) (p : Bool) :=
  let z := plus a.size a.start
  let v := if p then z else a.start
  let ok := applyWord (· ||| ·) (slt x a.start) (slt x z)
  applyWord (· ||| ·) (plus ok 0xffffffffffffffff) (mv v)

private theorem mask_eq (x : Addr) (a : Region) : mask x a (past x a) = endpoint x a := by
  have zero_or (w : Addr) : (0 : Addr) ||| w = w := BitVec.zero_or
  simp only [mask,plus_eq,BitVec.add_comm a.size,slt,past,endpoint,mv_word,applyWord_eq]
  cases x.ult a.start <;> cases x.ult (a.start + a.size) <;>
    simp only [ite_true,ite_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      show ((1:Addr) ||| 1) + 0xffffffffffffffff = 0 by decide,
      show ((1:Addr) ||| 0) + 0xffffffffffffffff = 0 by decide,
      show (1:Addr) + 0xffffffffffffffff = 0 by decide,
      show (0:Addr) + 0xffffffffffffffff = BitVec.allOnes 64 by decide,
      zero_or,BitVec.allOnes_or]

private def boundRegs (q : Context) (r : RegMap) (tag : BitVec 8) (i : Nat) (acc : Addr) :=
  ((((q.regs r).set 7 (wide tag)).set 28 (ptr i + 8)).set 29 acc).set 30 (ptr q.k + 8)

private theorem decoded (q : Context) (r : RegMap) (i : Nat) (a : Region) (tag : BitVec 8)
    (acc out : Addr) (p keep done : Bool) :
    let v := ((boundRegs q r tag i acc).set 31 a.start).set 22 a.size
    obligations (fun _ => true) (if done then emit else boundMinPC) (boundInv tag q (i+1) out)
      (rv_next% base [227]) ⟨v,q.mem⟩ (normalizeRegions_at225.drop 2 ++ select p keep) =
      (bcond .BGEU q.x a.start = p ∧ bcond .BLTU acc (mask q.x a p) = keep ∧
       bcond .BEQ (plus (ptr i + 8) 24) (ptr q.k + 8) = done ∧ q.kept ∧
       wide tag = wide tag ∧ plus (ptr i + 8) 24 = ptr (i+1) + 8 ∧
       (if keep then acc else mv (mask q.x a p)) = out ∧ ptr q.k + 8 = ptr q.k + 8) := by
  dsimp only
  cases p <;> cases keep <;> cases done <;> kernel_rfl

theorem boundStep (q : Context) (tag : BitVec 8) : (boundFold q.x tag).Step q := by
  intro i a acc s hi hk ha hs
  obtain ⟨r,m⟩ := s
  obtain ⟨fr,h7,h28,h29,h30⟩ := hs
  obtain ⟨hr,hm⟩ := Context.frame_eq fr
  dsimp only at h7 h28 h29 h30 hr hm
  have eq : boundRegs q r tag i acc = r := by
    rw [boundRegs,hr,set_known r _ _ h7,set_known r _ _ h28,set_known r _ _ h29,set_known r _ _ h30]
  have checks := decoded q r i a tag acc ((boundFold q.x tag).update acc a) (past q.x a)
    (acc.ult (endpoint q.x a)) (decide (i+1=q.k))
  dsimp only at checks
  rw [eq,mask_eq,mv_word,plus_eq,ptrOff_succ] at checks
  have ok := Eq.mpr checks (And.intro rfl (And.intro rfl (And.intro (ptr_test (i+1) q.k hi hk 8)
    (And.intro q.kept_ok (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))))
  rw [show (boundFold q.x tag).ops acc a = normalizeRegions_at225[0] :: normalizeRegions_at225[1] ::
      (normalizeRegions_at225.drop 2 ++ select (past q.x a) (acc.ult (endpoint q.x a))) from rfl,hm]
  unfold Context.mem
  obtain ⟨fa,fb,_⟩ := fields i (by omega)
  rw [load .ld 31 28 0xff8 (ptr i) (rv_next% base [226]) fa ha.1 (by
    rw [effective,h28,BitVec.add_assoc]; exact BitVec.add_zero _)]
  rw [load .ld 22 28 0 (ptr i + 8) (rv_next% base [227]) fb ha.2.1 (by
    change r.get 28 + _ = _
    rw [h28]; exact BitVec.add_zero _)]
  simp only [decide_eq_true_eq] at ok
  exact Conditions.sound ok

end Search
end M0.Runtime.Geometry.Normalize
