import M0.Memory.Regions.Normalize.Result

/-! Physical interval properties of the decoded table. Endpoints are
computed in Nat so wrapping a machine address cannot satisfy a bound. -/
namespace M0.Regions.Normalize
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

theorem linked_valid : linkedRegions.Valid := by constructor <;> decide +kernel

theorem partition : Partition 0 ram.stop expected := linked_valid.partition

theorem disjoint : expected.Pairwise fun x y => x.stop ≤ y.start.toNat :=
  partition.separated

theorem excludes_reserved (x : Region) (hx : x ∈ expected) (ht : x.tag = 8) :
    ram.start.toNat ≤ x.start.toNat ∧ x.stop ≤ ram.stop ∧
    (x.stop ≤ KA.linked.physBase.toNat ∨ kernelEnd.toNat ≤ x.start.toNat) ∧
    (x.stop ≤ dtb.toNat ∨ dtbEnd.toNat ≤ x.start.toNat) := by
  obtain ⟨⟨lo,hi⟩,hk,hd⟩ := linked_valid.usable x hx ht
  exact ⟨lo,hi,hk,hd⟩

theorem read_congr {xs ys : Bytes} {off n : Nat}
    (h : ∀ i, off ≤ i → i < off + n → xs i = ys i) :
    read xs off n = read ys off n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Early.read, Early.read, h (off+n) (by omega) (by omega), ih (by intros; apply h <;> omega)]

theorem transferFor {xs ys : Bytes} {rs : List Region} (hlen : rs.length ≤ 512)
    (h : encodes xs rs)
    (eq : ∀ i, i < 0x3008 → xs i = ys i) : encodes ys rs := by
  refine ⟨(read_congr (fun i _ hi => (eq i hi).symm)).trans h.1, ?_⟩
  intro i hi
  obtain ⟨a,b,c⟩ := h.2 i hi
  refine ⟨?_,?_,?_⟩
  · exact (read_congr (fun j _ hj => (eq j (by omega)).symm)).trans a
  · exact (read_congr (fun j _ hj => (eq j (by omega)).symm)).trans b
  · exact (eq _ (by omega)).symm.trans c

theorem transfer {xs ys : Bytes} (h : encodes xs expected)
    (eq : ∀ i, i < 0x3008 → xs i = ys i) : encodes ys expected :=
  transferFor (by decide) h eq

end M0.Regions.Normalize
