import M0.Runtime.Geometry.Selection.Compare

/-! Execute the allocator scan on any nonempty sequence of readable records.
No order assumption is needed to compare the lengths of individual spans. -/
namespace M0.Runtime.Geometry.Selection
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Conditions M0.Allocator.Sites
open M0.FrameMeta.Extrema (Row Rows limit cursor)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

open M0.FrameMeta.Extrema (readAt branch limit_cons limit_ne)

variable {bank : RamBank} {m : Memory} {r : RegMap} {p e : Addr}
    {s : Winners} {x : Region} {xs : List Region}

private def tagged (r : RegMap) (x : Region) := r.set 7 (BitVec.setWidth 64 x.tag)
private def basePC := rv_pc% KA.allocatorInit [65]

private theorem dispatch (row : Row bank m p x) (live : Live r p e s) :
    Early.run loopPC ⟨r,m⟩ allocatorInit_at63 bank =
      some ((if x.tag = 8 then basePC else nextPC),⟨tagged r x,m⟩) := by
  have tag : ∀ i : Fin 256,
      bcond .BNE (BitVec.setWidth 64 (BitVec.ofNat 8 i.val)) 8 =
        decide (BitVec.ofNat 8 i.val ≠ 8) := by decide +kernel
  have eq : bcond .BNE (BitVec.setWidth 64 x.tag) 8 = decide (x.tag ≠ 8) := by
    simpa using tag ⟨x.tag.toNat,x.tag.isLt⟩
  unfold allocatorInit_at63
  rw [readAt .lbu 7 11 0 p (rv_pc% KA.allocatorInit [64]) row.tag
    (by rw [effective,live.2.2.1]; exact BitVec.add_zero _)]
  rw [show (if x.tag = 8 then basePC else nextPC) =
      (if decide (x.tag ≠ 8) then nextPC else basePC) by simp only [decide_eq_true_eq,ite_not]]
  exact branch .BNE 7 5 0x1ff6 _ _ _ (by
    change bcond .BNE (BitVec.setWidth 64 x.tag) (r.get 5) = _
    rwa [live.1])

private theorem loads (row : Row bank m p x) (live : Live r p e s) (tag : x.tag = 8) :
    Early.run basePC ⟨r,m⟩ ((visitBody x s).take 2) bank =
      some (comparePC,⟨(r.set 7 x.start).set 28 x.size,m⟩) := by
  have prefixEq : (visitBody x s).take 2 = allocatorInit_at65.take 2 := by
    rw [visitBody,ite_eq_left tag]
    cases classify x <;> rfl
  rw [prefixEq]
  unfold allocatorInit_at65
  rw [show List.take 2 _ = [allocatorInit_at65[0],allocatorInit_at65[1]] from rfl]
  rw [readAt .ld 7 11 4080 (p-16) (rv_pc% KA.allocatorInit [66]) row.start
    (by rw [effective,live.2.2.1,BitVec.sub_eq_add_neg]; rfl)]
  rw [readAt .ld 28 11 4088 (p-8) comparePC row.size (by
    change r.get 11 + BitVec.signExtend 64 4088#12 = p - 8
    rw [live.2.2.1,BitVec.sub_eq_add_neg]; rfl)]
  rfl

private theorem handle (row : Row bank m p x) (live : Live r p e s)
    (v : s.Valid) (ok : SoundRow x) :
    ∃ q, Early.run loopPC ⟨r,m⟩ (allocatorInit_at63 ++ visitBody x s) bank = some (nextPC,⟨q,m⟩) ∧
      Live q p e (s.step x) := by
  have tag := dispatch row live
  by_cases hit : x.tag = 8
  · rw [ite_eq_left hit] at tag
    have first : Live (tagged r x) p e s := live
    obtain ⟨q,out,after⟩ := comparePools bank m first v ok hit
    have exec := run_chain tag (run_chain (loads row first hit) out)
    rw [List.take_append_drop] at exec
    exact ⟨q,exec,after⟩
  · rw [ite_eq_right hit] at tag
    rw [visitBody,ite_eq_right hit,List.append_nil,Winners.step,ite_eq_right hit]
    exact ⟨_,tag,live⟩

private theorem advance (bank : RamBank) (m : Memory) (live : Live r p e s) :
    ∃ q, Early.run nextPC ⟨r,m⟩ allocatorInit_at61 bank =
        some ((if p+24 = e then splitPC else loopPC),⟨q,m⟩) ∧ Live q (p+24) e s := by
  let q := r.set 11 (p+24)
  refine ⟨q,?_,?_⟩
  · have eq : applyWord (· + ·) (r.get 11) 24 = p + 24 := by rw [applyWord_eq,live.2.2.1]
    change Early.run (rv_pc% KA.allocatorInit [62]) ⟨r.set 11 (applyWord (· + ·) (r.get 11) 24),m⟩
      [allocatorInit_at61[1]] bank = _
    rw [eq,show (if p+24 = e then splitPC else loopPC) =
      (if p+24 == e then splitPC else loopPC) by simp only [beq_iff_eq]]
    exact branch .BEQ 11 17 0x80 _ _ _ (by
      change bcond .BEQ (p+24) (r.get 17) = _
      rw [live.2.2.2.1]; rfl)
  · obtain ⟨t,c,_,rest⟩ := live
    exact ⟨t,c,rfl,rest⟩

theorem execute (ok : ∀ y ∈ xs, SoundRow y) (ne : xs ≠ [])
    (room : p.toNat + 24*xs.length < 2^64) (rows : Rows bank m p xs)
    (live : Live r p (limit p xs) s) (v : s.Valid) :
    ∃ q, Early.run loopPC ⟨r,m⟩ (trace s xs) bank = some (splitPC,⟨q,m⟩) ∧
      Live q (limit p xs) (limit p xs) (s.select xs) := by
  induction xs generalizing s p r with
  | nil => contradiction
  | cons x xs ih =>
    have hx := ok x List.mem_cons_self
    obtain ⟨q,one,current⟩ := handle rows.1 live v hx
    obtain ⟨u,moved,cont⟩ := advance bank m current
    rw [limit_cons] at moved cont ⊢
    have step := run_chain one moved
    rw [trace,← List.append_assoc,← List.append_assoc]
    by_cases last : xs = []
    · subst xs
      have eq : limit (p+24) [] = p+24 := by simp [limit]
      rw [ite_eq_left eq.symm] at step
      rw [trace,List.append_nil,eq]
      rw [eq] at cont
      exact ⟨u,step,cont⟩
    · simp only [List.length_cons] at room
      have rest : (p+24).toNat + 24*xs.length < 2^64 := by
        rw [BitVec.toNat_add,show (24 : Addr).toNat = 24 by rfl,Nat.mod_eq_of_lt (by omega)]
        omega
      rw [ite_eq_right (limit_ne _ (List.length_pos_iff.mpr last) rest)] at step
      obtain ⟨t,out,done⟩ := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)) last rest rows.2 cont
        (Winners.step_result v hx).1
      exact ⟨t,run_chain step out,done⟩

end M0.Runtime.Geometry.Selection
