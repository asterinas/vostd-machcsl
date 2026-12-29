import M0.Code.Advance
import M0.Runtime.Geometry.Search.Scan

/-! Compute the minimum tag after the first containing input row. The
bitwise mask turns every non-containing row into an unsigned byte 255. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

def covers (x : Addr) (a : Region) : Bool :=
  !(x.ult a.start) && x.ult (a.start + a.size)

def score (x : Addr) (a : Region) : BitVec 8 :=
  if covers x a then a.tag else 255

def keepTag (x : Addr) (acc : BitVec 8) (a : Region) := (wide acc).ult (wide (score x a))

def tagOps (keep : Bool) := normalizeRegions_at178 ++ ((if keep then [] else normalizeRegions_at191) ++ normalizeRegions_at176)

def tagInv (q : Context) (i : Nat) (acc : BitVec 8) (s : Early.State) : Prop :=
  q.frame s ∧ s.regs.get 7 = wide acc ∧ s.regs.get 28 = ptr i + 16 ∧
    s.regs.get 29 = ptr q.k + 16

def tagFold (x : Addr) : Fold (BitVec 8) where
  test := tagMinPC
  stop := boundPC
  update acc a := if keepTag x acc a then acc else score x a
  ops acc a := tagOps (keepTag x acc a)
  invariant := tagInv

private def mask (x : Addr) (a : Region) :=
  let m := (slt x a.start) ^^^ (0xffffffffffffffff : Addr)
  let ok := applyWord (· &&& ·) m (slt x (plus a.size a.start))
  byte (applyWord (· ||| ·) (plus ok 0xffffffffffffffff) (wide a.tag))

private theorem mask_eq (x : Addr) (a : Region) : mask x a = wide (score x a) := by
  have eq : ∀ t : Fin 256, ∀ b c : Bool,
      let n := word t.val
      let m := (if b then (1:Addr) else 0) ^^^ 0xffffffffffffffff
      let ok := applyWord (· &&& ·) m (if c then 1 else 0)
      byte (applyWord (· ||| ·) (plus ok 0xffffffffffffffff) n) =
        if !b && c then n else wide 255 := by decide +kernel
  rw [score,apply_ite wide]
  simp only [mask,slt,plus_eq a.size,BitVec.add_comm a.size,covers]
  simpa [word,wide,BitVec.setWidth_eq] using
    eq ⟨a.tag.toNat,a.tag.isLt⟩ (x.ult a.start) (x.ult (a.start + a.size))

private def tagRegs (q : Context) (r : RegMap) (i : Nat) (acc : BitVec 8) :=
  (((q.regs r).set 7 (wide acc)).set 28 (ptr i + 16)).set 29 (ptr q.k + 16)

private def loaded (r : RegMap) (a : Region) :=
  ((r.set 30 a.start).set 31 a.size).set 21 (wide a.tag)

private def tailOps (keep : Bool) := normalizeRegions_at178.drop 3 ++ ((if keep then [] else normalizeRegions_at191) ++ normalizeRegions_at176)

private theorem decoded (q : Context) (r : RegMap) (i : Nat) (a : Region) (acc out : BitVec 8)
    (keep done : Bool) :
    obligations (fun _ => true) (if done then boundPC else tagMinPC) (tagInv q (i+1) out)
      (rv_next% base [181]) ⟨loaded (tagRegs q r i acc) a,q.mem⟩ (tailOps keep) =
      (bcond .BLTU (byte (wide acc)) (mask q.x a) = keep ∧
       bcond .BEQ (plus (ptr i + 16) 24) (ptr q.k + 16) = done ∧ q.kept ∧
       (if keep then byte (wide acc) else mv (mask q.x a)) = wide out ∧
       plus (ptr i + 16) 24 = ptr (i+1) + 16 ∧ ptr q.k + 16 = ptr q.k + 16) := by
  cases keep <;> cases done <;> kernel_rfl

theorem tagStep (q : Context) : (tagFold q.x).Step q := by
  intro i a acc s hi hk ha hs
  obtain ⟨r,m⟩ := s
  obtain ⟨fr,h7,h28,h29⟩ := hs
  obtain ⟨hr,hm⟩ := Context.frame_eq fr
  dsimp only at h7 h28 h29 hr hm
  have eq : tagRegs q r i acc = r := by
    rw [tagRegs,hr,set_known r _ _ h7,set_known r _ _ h28,set_known r _ _ h29]
  have checks := decoded q r i a acc ((tagFold q.x).update acc a) (keepTag q.x acc a) (decide (i+1=q.k))
  rw [eq,byte_wide,mask_eq,mv_word,plus_eq,ptrOff_succ] at checks
  have ok := Eq.mpr checks (And.intro rfl (And.intro (ptr_test (i+1) q.k hi hk 16)
    (And.intro q.kept_ok (And.intro (by dsimp [tagFold]; split <;> rfl) (And.intro rfl rfl)))))
  rw [show (tagFold q.x).ops acc a = normalizeRegions_at178[0] :: normalizeRegions_at178[1] :: normalizeRegions_at178[2] ::
      tailOps (keepTag q.x acc a) from rfl,hm]
  unfold Context.mem
  obtain ⟨fa,fb,fc⟩ := fields i (by omega)
  rw [load .ld 30 28 0xff0 (ptr i) (rv_next% base [179]) fa ha.1 (by
    rw [effective,h28,BitVec.add_assoc]; exact BitVec.add_zero _)]
  rw [load .ld 31 28 0xff8 (ptr i + 8) (rv_next% base [180]) fb ha.2.1 (by
    change r.get 28 + _ = _
    rw [h28,BitVec.add_assoc]; rfl)]
  rw [load .lbu 21 28 0 (ptr i + 16) (rv_next% base [181]) fc (readTag ha) (by
    change r.get 28 + _ = _
    rw [h28]; exact BitVec.add_zero _)]
  simp only [decide_eq_true_eq] at ok
  exact Conditions.sound ok

end Search
end M0.Runtime.Geometry.Normalize
