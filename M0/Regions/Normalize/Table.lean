import M0.Regions.Normalize.Result

/-! Physical interval properties of the decoded table. Endpoints are
computed in Nat so wrapping a machine address cannot satisfy a bound. -/
namespace M0.Regions.Normalize
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def Region.stop (x : Region) := x.start.toNat + x.size.toNat

def Region.contains (x : Region) (a : Nat) :=
  x.start.toNat ≤ a ∧ a < x.stop

def Partition (lo hi : Nat) : List Region → Prop
  | [] => lo = hi
  | x :: rest => x.start.toNat = lo ∧ x.size.toNat > 0 ∧ lo % 4096 = 0 ∧
      x.size.toNat % 4096 = 0 ∧ Partition x.stop hi rest

theorem Partition.bounds {lo hi : Nat} {rs : List Region} (hp : Partition lo hi rs) :
    lo ≤ hi ∧ ∀ x ∈ rs, lo ≤ x.start.toNat ∧ x.stop ≤ hi := by
  induction rs generalizing lo with
  | nil => simp only [Partition] at hp; simp [hp]
  | cons x rs ih =>
    obtain ⟨hs,_,_,_,ht⟩ := hp
    obtain ⟨he,hall⟩ := ih ht
    have hm : lo ≤ x.stop := by unfold Region.stop; omega
    refine ⟨Nat.le_trans hm he, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · subst y; exact ⟨Nat.le_of_eq hs.symm, he⟩
    exact ⟨Nat.le_trans hm (hall y h).1, (hall y h).2⟩

theorem Partition.separated {lo hi : Nat} {rs : List Region} (hp : Partition lo hi rs) :
    rs.Pairwise fun x y => x.stop ≤ y.start.toNat := by
  induction rs generalizing lo with
  | nil => exact .nil
  | cons x rs ih =>
    obtain ⟨_,_,_,_,ht⟩ := hp
    exact .cons (fun y hy => (ht.bounds.2 y hy).1) (ih ht)

theorem Partition.covers {lo hi : Nat} {rs : List Region} (hp : Partition lo hi rs)
    (a : Nat) (h : lo ≤ a) (e : a < hi) : ∃ x ∈ rs, x.contains a := by
  induction rs generalizing lo with
  | nil => rw [Partition] at hp; omega
  | cons x rs ih =>
    obtain ⟨hs,_,_,_,ht⟩ := hp
    by_cases hc : a < x.stop
    · exact ⟨x, List.mem_cons_self, by rw [Region.contains, hs]; exact ⟨h,hc⟩⟩
    obtain ⟨y,hy,ha⟩ := ih ht (by omega)
    exact ⟨y, List.mem_cons_of_mem _ hy, ha⟩

theorem partition : Partition 0 ram.stop expected := by
  simp only [expected, Partition]
  decide +kernel

theorem disjoint : expected.Pairwise fun x y => x.stop ≤ y.start.toNat :=
  partition.separated

theorem excludes_reserved (x : Region) (hx : x ∈ expected) (ht : x.tag = 8) :
    ram.start.toNat ≤ x.start.toNat ∧ x.stop ≤ ram.stop ∧
    (x.stop ≤ KA.linked.physBase.toNat ∨ kernelEnd.toNat ≤ x.start.toNat) ∧
    (x.stop ≤ dtb.toNat ∨ dtbEnd.toNat ≤ x.start.toNat) := by
  simp only [expected, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h <;> subst x <;> revert ht <;> decide +kernel

theorem read_congr {xs ys : Bytes} {off n : Nat}
    (h : ∀ i, off ≤ i → i < off + n → xs i = ys i) :
    read xs off n = read ys off n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Early.read, Early.read, h (off+n) (by omega) (by omega), ih (by intros; apply h <;> omega)]

theorem transfer {xs ys : Bytes} (h : encodes xs expected)
    (eq : ∀ i, i < 0x3008 → xs i = ys i) : encodes ys expected := by
  refine ⟨(read_congr (fun i _ hi => (eq i hi).symm)).trans h.1, ?_⟩
  intro i hi
  have hi' : i < 6 := hi
  obtain ⟨a,b,c⟩ := h.2 i hi
  refine ⟨?_,?_,?_⟩
  · exact (read_congr (fun j _ hj => (eq j (by omega)).symm)).trans a
  · exact (read_congr (fun j _ hj => (eq j (by omega)).symm)).trans b
  · exact (eq _ (by omega)).symm.trans c

end M0.Regions.Normalize
