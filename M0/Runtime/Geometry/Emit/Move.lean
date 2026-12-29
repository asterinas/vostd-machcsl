import M0.Code.Advance
import M0.Runtime.Geometry.Emit.Coalesce
import Batteries.Tactic.OpenPrivate

/-! After a previous merge, the output index trails the input index.
A different tag triggers three loads before the three stores, including
the padding after the tag. The unread suffix must remain intact. -/
namespace M0.Runtime.Geometry.Normalize.Compact
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge
open M0.FrameMeta.Extrema (readAt branch)
open private atVA fits field offset from M0.Runtime.Geometry.Emit.Coalesce

set_option maxHeartbeats 4600000
set_option maxRecDepth 32768

def movePC := rv_next% base [290]
def moveSites := normalizeRegions_at290 ++ normalizeRegions_at291

def shifted (xs : Bytes) (i j : Fin 512) :=
  let a := i.val*24
  let b := j.val*24
  let ys := write xs a 8 (read xs b 8)
  let ys := write ys (a+8) 8 (read xs (b+8) 8)
  write ys (a+16) 8 (read xs (b+16) 8)

theorem copied (xs : Bytes) (i j : Fin 512) {x : Region} (row : x.atOffset xs (j.val*24)) :
    x.atOffset (shifted xs i j) (i.val*24) := by
  simp (disch := omega) only [Region.atOffset,shifted,readDisjoint,readBack,row.1,row.2.1,true_and]
  rw [write,ite_eq_left (by omega),Nat.sub_self,nth_read _ _ _ _ (by decide),Nat.add_zero,row.2.2]

theorem untouched (xs : Bytes) (i j : Fin 512) {k : Nat} (h : k < i.val*24 ∨ i.val*24+24 ≤ k) :
    shifted xs i j k = xs k := by
  unfold shifted
  repeat rw [write,ite_eq_right (by omega)]

theorem shifted_self (xs : Bytes) (i : Fin 512) : shifted xs i i = xs := by
  simp only [shifted,write_same]

def regsAfter (r : RegMap) (xs : Bytes) (off : Nat) :=
  ((r.set 5 (Early.read xs off 8)).set 6 (Early.read xs (off+8) 8)).set 7 (Early.read xs (off+16) 8)

def moves := normalizeRegions_at291.take 6

private theorem slots (i : Fin 512) :
    fits (i.val*24+0) 8 ∧ fits (i.val*24+8) 8 ∧ fits (i.val*24+16) 8 := by
  have all : ∀ j : Fin 512, fits (j.val*24+0) 8 ∧ fits (j.val*24+8) 8 ∧ fits (j.val*24+16) 8 := by
    unfold fits
    decide +kernel
  exact all i

private theorem loads {r : RegMap} (xs dst : Bytes) (j : Fin 512)
    (src : r.get 14 = tmp + word (j.val*24+16)) :
    Early.run (rv_next% base [291]) ⟨r,work xs dst⟩ (moves.take 3) =
      some ((rv_next% base [294]),⟨regsAfter r xs (j.val*24),work xs dst⟩) := by
  rw [show moves.take 3 = [normalizeRegions_at291[0],normalizeRegions_at291[1],normalizeRegions_at291[2]] by rfl]
  obtain ⟨a,b,c⟩ := slots j
  rw [readAt .ld 5 14 4080 _ (rv_next% base [292]) (field a xs dst)
    (by rw [effective,src]; exact offset (k := 16) _ (by rfl))]
  rw [readAt .ld 6 14 4088 _ (rv_next% base [293]) (field b xs dst) (by
    change r.get 14 + BitVec.signExtend 64 (4088#12) = _
    rw [src]; exact offset (k := 16) _ (by rfl))]
  rw [readAt .ld 7 14 0 _ (rv_next% base [294]) (field c xs dst) (by
    change r.get 14 + BitVec.signExtend 64 (0#12) = _
    rw [src]; exact offset (k := 16) _ (by rfl))]
  rfl

private theorem stores {r : RegMap} (xs dst : Bytes) (i j : Fin 512)
    (dest : r.get 11 = tmp + word (i.val*24)) :
    let t := regsAfter r xs (j.val*24)
    Early.run (rv_next% base [294]) ⟨t,work xs dst⟩ (moves.drop 3) =
      some ((rv_next% base [297]),⟨t,work (shifted xs i j) dst⟩) := by
  dsimp only
  rw [show moves.drop 3 = [normalizeRegions_at291[3],normalizeRegions_at291[4],normalizeRegions_at291[5]] by rfl]
  obtain ⟨a,b,c⟩ := slots i
  unfold work
  rw [run_store .sd 11 5 0 _ (rv_next% base [295]) _ (by kernel_rfl) rfl (by kernel_rfl) (by
    change r.get 11 + BitVec.signExtend 64 (0#12) = _
    rw [dest]; exact offset (k := 0) _ (by rfl)) a.1 a.2.1 a.2.2]
  rw [run_store .sd 11 6 8 _ (rv_next% base [296]) _ (by kernel_rfl) rfl (by kernel_rfl) (by
    change r.get 11 + BitVec.signExtend 64 (8#12) = _
    rw [dest]; exact offset (k := 0) _ (by rfl)) b.1 b.2.1 b.2.2]
  rw [run_store .sd 11 7 16 _ (rv_next% base [297]) _ (by kernel_rfl) rfl (by kernel_rfl) (by
    change r.get 11 + BitVec.signExtend 64 (16#12) = _
    rw [dest]; exact offset (k := 0) _ (by rfl)) c.1 c.2.1 c.2.2]
  rfl

private theorem room {r : RegMap} (m : Memory) (i : Fin 512)
    (limit : r.get 17 = 511) (idx : r.get 13 = word i.val) :
    Early.run movePC ⟨r,m⟩ normalizeRegions_at290 = some ((rv_next% base [291]),⟨r,m⟩) := by
  rw [show normalizeRegions_at290 = [normalizeRegions_at290[0]] by rfl]
  exact branch .BLTU 17 13 0x11e (rv_next% base [372]) (rv_next% base [291]) false (by
    rw [limit,idx,bcond,BitVec.ult_eq_decide,decide_eq_false_iff_not,word,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    change ¬ 511 < i.val
    omega)

private theorem bump {r : RegMap} (m : Memory) (i : Fin 512) (idx : r.get 13 = word i.val) :
    Early.run (rv_next% base [297]) ⟨r,m⟩ (normalizeRegions_at291.drop 6) =
      some (resume r,⟨r.set 13 (word (i.val+1)),m⟩) := by
  have step : Early.run (rv_next% base [297]) ⟨r,m⟩ (normalizeRegions_at291.drop 6) =
      Early.run (rv_next% base [298]) ⟨r.set 13 (applyWord (· + ·) (r.get 13) 1),m⟩ [normalizeRegions_at291[7]] := by
    kernel_rfl
  rw [step,idx,applyWord_eq,show word i.val + 1 = word (i.val+1) by
    rw [word,word,BitVec.ofNat_add]; rfl]
  rw [resume,show (if r.get 28 == r.get 10 then (rv_next% base [299]) else (rv_next% base [278])) =
    (if !(r.get 28 == r.get 10) then (rv_next% base [278]) else (rv_next% base [299])) by
      cases r.get 28 == r.get 10 <;> rfl]
  exact branch .BNE 28 10 0x1fbc (rv_next% base [278]) (rv_next% base [299]) _ (by rfl)

theorem moveDown {r : RegMap} (xs dst : Bytes) {i j : Fin 512} (earlier : i.val ≤ j.val)
    (limit : r.get 17 = 511) (idx : r.get 13 = word i.val)
    (dest : r.get 11 = tmp + word (i.val*24)) (src : r.get 14 = tmp + word (j.val*24+16))
    {x : Region} (row : x.atOffset xs (j.val*24)) :
    let after := shifted xs i j
    let q := (regsAfter r xs (j.val*24)).set 13 (word (i.val+1))
    Early.run movePC ⟨r,work xs dst⟩ moveSites = some (resume r,⟨q,work after dst⟩) ∧
    x.atOffset after (i.val*24) ∧
    ∀ k, k < i.val*24 ∨ j.val*24 ≤ k → after k = xs k := by
  have keep : ∀ k, k < i.val*24 ∨ j.val*24 ≤ k → shifted xs i j k = xs k := by
    intro k hk
    by_cases eq : i.val = j.val
    · rw [Fin.ext eq,shifted_self]
    exact untouched xs i j (by omega)
  refine ⟨?_,copied xs i j row,keep⟩
  rw [show moveSites = normalizeRegions_at290 ++ ((moves.take 3 ++ moves.drop 3) ++ normalizeRegions_at291.drop 6) by rfl]
  exact run_chain (room _ i limit idx)
    (run_chain (run_chain (loads xs dst j src) (stores xs dst i j dest)) (bump _ i idx))

/-- From the two tag loads through the next loop decision. The buffer
before the output slot and the entire unread input suffix are unchanged. -/
theorem distinct {r : RegMap} (xs dst : Bytes) {i j k : Fin 512} (p : pointers r i j)
    (space : k.val = i.val + 1) (earlier : k.val ≤ j.val)
    (limit : r.get 17 = 511) (idx : r.get 13 = word k.val)
    {x y : Region} (left : x.atOffset xs (i.val*24)) (right : y.atOffset xs (j.val*24))
    (diff : y.tag ≠ x.tag) :
    let after := shifted xs k j
    (∃ q, Early.run comparePC ⟨r,work xs dst⟩ (compareSites ++ moveSites) =
      some (resume r,⟨q,work after dst⟩) ∧ q.get 13 = word (k.val+1) ∧
      ∀ l : Reg, l ≠ 5#5 → l ≠ 6#5 → l ≠ 7#5 → l ≠ 13#5 → q.get l = r.get l) ∧
    y.atOffset after (k.val*24) ∧
    ∀ t, t < k.val*24 ∨ j.val*24 ≤ t → after t = xs t := by
  have check := test p xs dst
  dsimp only at check
  rw [tag right,tag left,ite_eq_right (fun h => diff (beq_iff_eq.mp h))] at check
  have dest : r.get 11 = tmp + word (k.val*24) := by
    rw [p.1,show k.val*24 = i.val*24+24 by omega]
  obtain ⟨run,row,keep⟩ := moveDown (r := tags r y.tag x.tag) xs dst earlier limit idx dest p.2 right
  refine ⟨⟨_,run_chain check run,rfl,?_⟩,row,keep⟩
  intro l h5 h6 h7 h13
  simp [regsAfter,tags,RegMap.get,RegMap.set,h5,h6,h7,h13]

end M0.Runtime.Geometry.Normalize.Compact
