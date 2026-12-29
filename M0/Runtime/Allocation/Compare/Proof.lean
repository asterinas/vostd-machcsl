import M0.Runtime.Allocation.Compare.Spec

/-! Byte comparisons, the decrement loop, and both returns of the linked
memcmp. The caller may observe the full difference or its nonzero
sign-extended low word. -/
namespace M0.Runtime.Allocation.Processors.Compare
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

variable {b : BootConfig} {m : Memory} {r t v : RegMap} {n k : Nat} {z : PAddr}

theorem Preserved.refl (r : RegMap) : Preserved r r := fun _ _ => rfl

theorem Preserved.trans (a : Preserved r t) (b : Preserved t v) : Preserved r v :=
  fun i hi => (b i hi).trans (a i hi)

theorem Preserved.set (same : Preserved r t) (d : Reg) (x : PAddr)
    (w : 10 ≤ d.toNat ∧ d.toNat ≤ 14 := by decide) : Preserved r (t.set d x) := by
  intro i hi
  have ne : i ≠ d := by intro eq; subst d; omega
  apply Eq.trans _ (same i hi)
  simp only [RegMap.get,RegMap.set,ite_eq_right ne]

theorem positive (small : n+1 < 2^64) : Ascii.idx (n+1) ≠ 0 := by
  intro eq
  have bad := congrArg BitVec.toNat eq
  rw [Ascii.idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at bad
  change n+1 = 0 at bad
  omega

theorem Scan.walk (h : Scan b m (r.get 10) (r.get 11) n k z)
    (len : r.get 12 = Ascii.idx n) (small : n < 2^64) :
    ∃ t, program.run b.ram (nextPC (Ascii.idx n)) ⟨r,m⟩ k = some (jumpPc (r.get 1),⟨t,m⟩) ∧
      Preserved r t ∧ t.get 10 = z := by
  induction n generalizing r z k with
  | zero =>
    cases h
    have ret : program.step b.ram endPC ⟨r,m⟩ =
        some (withWord (r.get 1) (fun x => jumpPc (x+0#64)),⟨r.set 10 0,m⟩) := by kernel_rfl
    rw [withWord_eq,BitVec.add_zero] at ret
    exact ⟨_,first (k := 0) ret rfl,(Preserved.refl r).set 10 0,rfl⟩
  | succ n ih =>
    rw [nextPC,ite_eq_left (bne_iff_ne.mpr (positive small))]
    cases h with
    | @diff _ _ _ x y l d neq =>
      have test : bcond .BNE (Load.lbu.extend x) (Load.lbu.extend y) = true := by
        apply bne_iff_ne.mpr
        intro eq
        apply delta_nonzero neq
        rw [delta,eq,BitVec.sub_self]
        rfl
      have exit : program.step b.ram diffPC ⟨loaded r x y,m⟩ =
          some (withWord (r.get 1) (fun x => jumpPc (x+0#64)),
            ⟨(loaded r x y).set 10 (applyWord (· - ·) (Load.lbu.extend x) (Load.lbu.extend y)),m⟩) := by
        kernel_rfl
      rw [withWord_eq,BitVec.add_zero,applyWord_eq] at exit
      have same : Preserved r (loaded r x y) :=
        ((Preserved.refl r).set 13 _).set 14 _
      exact ⟨_,first (loadPair l d true test) (first (k := 0) exit rfl),same.set 10 _,rfl⟩
    | @same _ _ _ _ _ x l d rest =>
      have dec : r.get 12 + 0xffffffffffffffff = Ascii.idx n := by
        rw [len,Ascii.idx,BitVec.ofNat_add,BitVec.add_assoc]
        change BitVec.ofNat 64 n + 0#64 = _
        exact BitVec.add_zero _
      have loop := Compare.step (r := r) l d dec
      have same : Preserved r (update r x (Ascii.idx n)) :=
        (((((Preserved.refl r).set 13 _).set 14 _).set 12 _).set 11 _).set 10 _
      obtain ⟨t,tail,kept,ret⟩ := ih (r := update r x (Ascii.idx n)) rest rfl (by omega)
      exact ⟨_,transfer loop tail,same.trans kept,ret⟩

theorem Scan.run (h : Scan b m (r.get 10) (r.get 11) n k z)
    (len : r.get 12 = Ascii.idx n) (small : n < 2^64) :
    ∃ t, program.run b.ram KA.memcmp ⟨r,m⟩ (k+1) = some (jumpPc (r.get 1),⟨t,m⟩) ∧
      Preserved r t ∧ t.get 10 = z := by
  have head : program.step b.ram KA.memcmp ⟨r,m⟩ = some (nextPC (Ascii.idx n),⟨r,m⟩) := by
    cases n with
    | zero =>
      have eq : program.step b.ram KA.memcmp ⟨r.set 12 (Ascii.idx 0),m⟩ =
          some (endPC,⟨r.set 12 (Ascii.idx 0),m⟩) := by kernel_rfl
      rw [set_known _ _ _ len] at eq
      exact eq
    | succ n =>
      have test : bcond .BEQ (r.get 12) (r.get 0) = false :=
        beq_eq_false_iff_ne.mpr (by rw [len]; exact positive small)
      have eq : program.step b.ram KA.memcmp ⟨r,m⟩ =
          (Act.run KA.memcmp pc ⟨r,m⟩
            (.core (.simple (.branch .BEQ 12 0 22))) b.ram).bind (suffixRun Blocks.memcmp_at0 1 b.ram) := by
        kernel_rfl
      rw [nextPC,ite_eq_left (bne_iff_ne.mpr (positive small)),eq,
        Allocation.branch (pc := KA.memcmp) (k := 22) test]
      rfl
  obtain ⟨t,tail,post⟩ := h.walk len small
  exact ⟨t,first head tail,post⟩

end M0.Runtime.Allocation.Processors.Compare
