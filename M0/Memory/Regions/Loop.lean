import M0.Memory.Regions.Step

/-! A positive number of equally sized records. The bound in a1 and
the range proof ensure that bne exits exactly after the last record. -/
namespace M0.Regions.Fill
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def filled (xs : Bytes) : Bytes := fun i => if i % 24 < 17 then 0 else xs i

def tail (xs : Bytes) : Bytes := fun i => xs (24 + i)

theorem first (xs : Bytes) (i : Nat) (hi : i < 24) : put xs i = filled xs i := by
  simp only [put, write, filled, Nat.mod_eq_of_lt hi, nthByte]
  by_cases h : i < 8
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  by_cases h' : i < 16
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp
  by_cases h'' : i < 17
  · rw [ite_eq_left (by omega), ite_eq_left h'']
    simp
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h'']

theorem rest (xs : Bytes) : tail (filled xs) = filled (tail xs) := by
  funext i
  unfold tail filled
  rw [show (24 + i) % 24 = i % 24 by omega]

theorem bounds {d : Addr} {n : Nat} (hd : Copy.Range d (24 + n)) :
    Copy.Range d 24 ∧ Copy.Range (d + 24) n ∧ (d + 24).toNat = d.toNat + 24 := by
  obtain ⟨ha, hl, hu⟩ := hd
  have he : (d + 24).toNat = d.toNat + 24 := by simp; omega
  exact ⟨⟨ha, hl, by omega⟩, ⟨by omega, by omega, by omega⟩, he⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem divide (d : Addr) (n : Nat) (xs : Bytes) :
    block (GF := GF) (phys d) (24 + n) xs ⊣⊢
      iprop(block (phys d) 24 xs ∗ block (phys (d + 24)) n (tail xs)) := by
  have he : phys (d + 24) = phys d + BitVec.ofNat 64 24 := by
    change phys (d + 24) = phys d + 24
    simp only [phys, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [BitVec.add_comm (24 : Addr)]
  rw [he]
  exact block_split _ _ _ _

variable {base : Addr} (h : CodeRange base 0x54)
  (r : RegMap) (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

include h hc

theorem one (d : Addr) (xs : Bytes) (hd : Copy.Range d 24) :
    path (GF := GF) cpu c (base + 0x40)
      iprop(gprFile cpu (r.set 10 d) ∗ block (phys d) 24 xs)
      (rowsAt base) (nextPC base r d)
      iprop(gprFile cpu (r.set 10 (d + 24)) ∗ block (phys d) 24 (filled xs)) := by
  have hp := (storePath h r cpu hc d xs hd).append ((advance h r cpu hc d).frame _)
  exact hp.consequence .rfl (sep_mono .rfl (block_congr (first xs)))

theorem loop (n : Nat) (d : Addr) (xs : Bytes) (hd : Copy.Range d (24 + 24 * n))
    (endPtr : d.toNat + (24 + 24 * n) = (r.get 11).toNat) :
    path (GF := GF) cpu c (base + 0x40)
      iprop(gprFile cpu (r.set 10 d) ∗ block (phys d) (24 + 24 * n) xs)
      (rowsAt base) (base + 0x52)
      iprop(gprFile cpu (r.set 10 (r.get 11)) ∗ block (phys d) (24 + 24 * n) (filled xs)) := by
  induction n generalizing d xs with
  | zero =>
    have he : d + 24 = r.get 11 := BitVec.eq_of_toNat_eq (by
      rw [(bounds hd).2.2]
      simpa using endPtr)
    have hs := one h r cpu hc d xs (bounds hd).1
    rw [nextPC, ite_eq_left he, he] at hs
    exact hs
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := bounds hd
    have ne : d + 24 ≠ r.get 11 := by
      intro e
      rw [e] at h2
      omega
    have hs := one h r cpu hc d xs h0
    rw [nextPC, ite_eq_right ne] at hs
    rw [show 24 * (n + 1) = 24 + 24 * n by omega] at h1 ⊢
    have ht := ih (d + 24) (tail xs) h1 (by omega)
    rw [← rest] at ht
    let t := iprop(block (GF := GF) (phys (d + 24)) (24 + 24 * n) (tail xs))
    let f := iprop(block (GF := GF) (phys d) 24 (filled xs))
    have hfirst := (hs.frame t).consequence
      (A := iprop(gprFile cpu (r.set 10 d) ∗ block (phys d) (24 + (24 + 24 * n)) xs))
      (B := iprop((gprFile cpu (r.set 10 (d + 24)) ∗ t) ∗ f))
      (by
        iintro ⟨Hr, H⟩
        icases (divide d (24 + 24 * n) xs).1 $$ H with ⟨Hf, Ht⟩
        unfold t
        iframe Hr Hf Ht)
      (by unfold t f; iintro ⟨⟨Hr, Hf⟩, Ht⟩; iframe Hr Hf Ht)
    refine (hfirst.reuse (ht.frame f)).consequence .rfl ?_
    unfold f
    iintro ⟨⟨Hr, Ht⟩, Hf⟩
    iframe Hr
    iapply (divide d (24 + 24 * n) (filled xs)).2
    iframe Hf Ht

end M0.Regions.Fill
