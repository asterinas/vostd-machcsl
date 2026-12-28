import M0.Memory.Copy.Step
import M0.Runtime.Early.EarlyMemory

/-! Correctness of the doubleword loop for arbitrary disjoint source
and destination blocks. Only the last load stays in the register file.
The two byte arrays are identical afterwards. -/

namespace M0.Copy
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def rest (xs : Bytes) : Bytes := fun i => xs (8 + i)

theorem rest_read (xs : Bytes) (off n : Nat) :
    read (rest xs) off n = read xs (8 + off) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Early.read, Early.read, ih]; simp only [rest, Nat.add_assoc]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def word (a : Addr) (v : Addr) : IProp GF := bytesPointsTo (phys a) 8 (DFrac.own 1) v

theorem split (a : Addr) (n : Nat) (xs : Bytes) :
    block (GF := GF) (phys a) (8 + n) xs ⊣⊢
    iprop(word a (read xs 0 8) ∗ block (phys (a + 8)) n (rest xs)) := by
  refine (block_split (phys a) 8 n xs).trans ?_
  have hp : phys (a + 8) = phys a + BitVec.ofNat 64 8 := by
    change phys (a + 8) = phys a + 8
    simp only [phys, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [BitVec.add_comm (8 : Addr)]
  rw [hp, show word (GF := GF) a (read xs 0 8) =
    block (phys a) 8 (nthByte (read xs 0 8)) by rfl]
  have he (i : Nat) (hi : i < 8) : nthByte (read xs 0 8) i = xs i := by
    simpa using nth_read xs 0 8 i hi
  exact ⟨sep_mono (block_congr (fun i hi => (he i hi).symm)) .rfl,
         sep_mono (block_congr he) .rfl⟩

variable (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)

variable {l : KernelLayout} (loc : Placement l)
include hc loc

theorem one (d s x v old : Addr) (hd : Range d 8) (hs : Range s 8) :
    path (GF := GF) cpu c (l.memcpyImpl + 0x90)
      iprop(gprFile cpu (pointers r d s x) ∗ word s v ∗ word d old)
      (loopAt l) (branchPC l r d)
      iprop(gprFile cpu (pointers r (d + 8) (s + 8) v) ∗ word s v ∗ word d v) := by
  have hl := (load cpu hc r loc d s x v hs).frame (word d old)
  have hw := (store cpu hc r loc d s v old hd).frame (word s v)
  have hm := hw.consequence
    (A := iprop((gprFile cpu (pointers r d s v) ∗ word s v) ∗ word d old))
    (B := iprop(gprFile cpu (pointers r d s v) ∗ word s v ∗ word d v))
    (by unfold word; iintro ⟨⟨Hr, Hs⟩, Hd⟩; iframe Hr Hd Hs)
    (by unfold word; iintro ⟨⟨Hr, Hd⟩, Hs⟩; iframe Hr Hd Hs)
  refine ((hl.append hm).append ((advance cpu hc r loc d s v).frame _)).consequence ?_ .rfl
  unfold word
  iintro ⟨Hr, Hs, Hd⟩
  iframe Hr Hs Hd

/-- The bound register and source endpoint identify the exact number
of remaining words. No address wraps around. -/
theorem loop (n : Nat) (d s sEnd x : Addr) (xs ys : Bytes)
    (hd : Range d (8 + 8 * n)) (hs : Range s (8 + 8 * n))
    (ed : d.toNat + (8 + 8 * n) = (r.get 13).toNat)
    (es : s.toNat + (8 + 8 * n) = sEnd.toNat) :
    path (GF := GF) cpu c (l.memcpyImpl + 0x90)
      iprop(gprFile cpu (pointers r d s x) ∗ block (phys s) (8 + 8 * n) xs ∗
        block (phys d) (8 + 8 * n) ys)
      (loopAt l) (l.memcpyImpl + 0xa0)
      iprop(gprFile cpu (pointers r (r.get 13) sEnd (read xs (8 * n) 8)) ∗
        block (phys s) (8 + 8 * n) xs ∗ block (phys d) (8 + 8 * n) xs) := by
  induction n generalizing d s x xs ys with
  | zero =>
    have hd' : d + 8 = r.get 13 := BitVec.eq_of_toNat_eq (by rw [hd.first.inc]; simpa using ed)
    have hs' : s + 8 = sEnd := BitVec.eq_of_toNat_eq (by rw [hs.first.inc]; simpa using es)
    have hp : branchPC l r d = (l.memcpyImpl + 0xa0) := by rw [branchPC, hd', ite_eq_right (Nat.lt_irrefl _)]
    have h := one cpu hc r loc d s x (read xs 0 8) (read ys 0 8) hd.first hs.first
    rw [hp, hd', hs'] at h
    refine h.consequence ?_ ?_
    · iintro ⟨Hr, Hs, Hd⟩
      icases (split s 0 xs).1 $$ Hs with ⟨Hw, _⟩
      icases (split d 0 ys).1 $$ Hd with ⟨Hv, _⟩
      iframe Hr Hw Hv
    · iintro ⟨Hr, Hs, Hd⟩
      iframe Hr
      isplitl [Hs]
      · iapply (split s 0 xs).2
        iframe Hs
        simp only [Early.block, List.range_zero]
        iempintro
      iapply (split d 0 xs).2
      iframe Hd
      simp only [Early.block, List.range_zero]
      iempintro
  | succ n ih =>
    have hi := hd.first.inc
    have hj := hs.first.inc
    have hp : branchPC l r d = (l.memcpyImpl + 0x90) := by unfold branchPC; rw [ite_eq_left (by omega)]
    have h := one cpu hc r loc d s x (read xs 0 8) (read ys 0 8) hd.first hs.first
    rw [hp] at h
    have he : 8 * (n + 1) = 8 + 8 * n := by omega
    have hd' := hd.rest
    have hs' := hs.rest
    rw [he] at hd' hs' ⊢
    have ht := ih (d + 8) (s + 8) (read xs 0 8) (rest xs) (rest ys) hd' hs'
      (by omega) (by omega)
    rw [rest_read] at ht
    let rem := iprop(block (GF := GF) (phys (s + 8)) (8 + 8 * n) (rest xs) ∗
      block (phys (d + 8)) (8 + 8 * n) (rest ys))
    let head := iprop(word (GF := GF) s (read xs 0 8) ∗ word d (read xs 0 8))
    have h1 := (h.frame rem).consequence
      (A := iprop(gprFile cpu (pointers r d s x) ∗ block (phys s) (8 + (8 + 8 * n)) xs ∗
        block (phys d) (8 + (8 + 8 * n)) ys))
      (B := iprop((gprFile cpu (pointers r (d + 8) (s + 8) (read xs 0 8)) ∗ rem) ∗ head))
      (by
        unfold rem
        iintro ⟨Hr, Hs, Hd⟩
        icases (split s (8 + 8 * n) xs).1 $$ Hs with ⟨Hs, Hst⟩
        icases (split d (8 + 8 * n) ys).1 $$ Hd with ⟨Hd, Hdt⟩
        iframe Hr Hs Hd Hst Hdt)
      (by unfold head; iintro ⟨⟨Hr, Hs, Hd⟩, Ht⟩; iframe Hr Hs Hd Ht)
    refine (h1.reuse (ht.frame head)).consequence .rfl ?_
    unfold head
    iintro ⟨⟨Hr, Hst, Hdt⟩, Hs, Hd⟩
    iframe Hr
    isplitl [Hs Hst]
    · iapply (split s (8 + 8 * n) xs).2
      iframe Hs Hst
    iapply (split d (8 + 8 * n) xs).2
    iframe Hd Hdt

end M0.Copy
