import M0.Memory.Init.InitMemEarly
import M0.Boot.Paging.BssRows

/-! Reuse the actual stores proved by the assembly loop when the
kernel later accesses BSS globals. The unallocated intervals stay
available for subsequent proofs. -/

namespace M0.Bss
open MachCSL Iris Iris.BI Iris.ProofMode
open Rust.PostFdt

def endPA : PAddr := startPA + BitVec.ofNat 64 size

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Consecutive one-byte stores give a single contiguous zero block. -/
theorem cleared_block (base : PAddr) (n : Nat) :
    region (GF := GF) base (fun _ => 0) n ⊢ Early.block base n (fun _ => 0) := by
  induction n generalizing base with
  | zero =>
    unfold Early.block
    exact BigSepL.bigSepL_nil_intro
  | succ n ih =>
    have hbyte : bytesPointsTo (GF := GF) base 1 (DFrac.own 1) 0 ⊢
        Early.block base 1 (fun _ => 0) := by
      unfold bytesPointsTo ctxBytes Early.block
      simp [nthByte]
    rw [region, Nat.add_comm n 1]
    exact (sep_mono hbyte (ih (base + 1))).trans
      (Early.block_split base 1 n (fun _ => 0)).2

/-- The half-open interval from `lo` up to `hi`. -/
def zeroRange (lo hi : PAddr) : IProp GF :=
  Early.block lo (hi.toNat - lo.toNat) (fun _ => 0)

theorem zero_split (a b c : PAddr)
    (h : a.toNat ≤ b.toNat ∧ b.toNat ≤ c.toNat := by decide +kernel) :
    zeroRange (GF := GF) a c ⊢ zeroRange a b ∗ zeroRange b c := by
  have haddr : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show b.toNat - a.toNat < 2^64 by omega), Nat.add_sub_of_le h.1,
      Nat.mod_eq_of_lt b.isLt]
  have hs := (Early.block_split (GF := GF) a (b.toNat - a.toNat) (c.toNat - b.toNat)
    (fun _ => 0)).1
  rw [haddr, show b.toNat - a.toNat + (c.toNat - b.toNat) = c.toNat - a.toNat by omega] at hs
  exact hs

/-- Free zero-filled intervals in BSS. Each request consumes a range in
one interval and leaves both sides available for later writes. No
ordering of the requests or of the global symbols is required. -/
abbrev Gaps := List (PAddr × PAddr)

namespace Gaps

def covers (a : PAddr) (n : Nat) (r : PAddr × PAddr) : Bool :=
  r.1.toNat ≤ a.toNat && a.toNat + n ≤ r.2.toNat

def remove (a : PAddr) (n : Nat) : Gaps → Gaps
  | [] => []
  | r :: rs =>
    if covers a n r then (r.1,a) :: (a + BitVec.ofNat 64 n,r.2) :: rs
    else r :: remove a n rs

def own : Gaps → IProp GF
  | [] => iprop(emp)
  | r :: rs => iprop(zeroRange r.1 r.2 ∗ own rs)

/-- A successful bounds check transfers ownership of exactly the
requested bytes, retaining zero-fill proofs for the residual gaps. -/
theorem carve (a : PAddr) (n : Nat) (rs : Gaps)
    (hit : rs.any (covers a n) = true := by decide +kernel) :
    own (GF := GF) rs ⊢ Early.block a n (fun _ => 0) ∗ own (remove a n rs) := by
  induction rs with
  | nil => simp at hit
  | cons r rs ih =>
    rw [List.any_cons,Bool.or_eq_true] at hit
    rw [remove,own]
    by_cases h : covers a n r = true
    · rw [ite_eq_left h,own,own]
      simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
      have e : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have hr : zeroRange (GF := GF) a (a + BitVec.ofNat 64 n) =
          Early.block a n (fun _ => 0) := by
        rw [zeroRange,e,Nat.add_sub_cancel_left]
      iintro ⟨H,Hrest⟩
      icases zero_split r.1 a r.2 (by omega) $$ H with ⟨Hlo,H⟩
      icases zero_split a (a + BitVec.ofNat 64 n) r.2 (by omega) $$ H with ⟨H,Hhi⟩
      rw [← hr]
      iframe H Hlo Hhi Hrest
    · rw [ite_eq_right h,own]
      iintro ⟨Hr,H⟩
      icases ih (hit.resolve_left h) $$ H with ⟨Ha,Hrest⟩
      iframe Ha Hr Hrest

end Gaps

/-- Keep the complete doubleword containing the FDT status available
for the later CPU-local copy. The other status is accessed as a word. -/
def remaining (lo hi tree info : PAddr) :=
  Gaps.remove (info + 0x3070) 4 (Gaps.remove tree 64 [(lo,hi)])

def globalsRest (lo hi tree info : PAddr) : IProp GF := iprop%
  Early.block (tree + 56 + 4) 4 (fun _ => 0) ∗ Gaps.own (remaining lo hi tree info)

theorem split_globals_at {lo hi tree info : PAddr}
    (h : KernelLayout.globalSlots lo.toNat hi.toNat tree.toNat info.toNat) :
    zeroRange (GF := GF) lo hi ⊢
      words tree 7 (fun _ => 0) ∗ status (tree + 56) 0 ∗ status (info + 0x3070) 0 ∗
      globalsRest lo hi tree info := by
  unfold KernelLayout.globalSlots at h
  have ok : Gaps.covers tree 64 (lo,hi) = true := by
    simp only [Gaps.covers,Bool.and_eq_true,decide_eq_true_eq]
    omega
  have tail : (info + 0x3070).toNat = info.toNat + 0x3070 := by
    simp only [BitVec.toNat_add, show (0x3070 : PAddr).toNat = 0x3070 by rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have stop : (tree + BitVec.ofNat 64 64).toNat = tree.toNat + 64 := by
    simp only [BitVec.toNat_add, show (BitVec.ofNat 64 64).toNat = 64 by rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have found : (Gaps.remove tree 64 [(lo,hi)]).any (Gaps.covers (info + 0x3070) 4) = true := by
    rw [Gaps.remove,ite_eq_left ok]
    simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,Gaps.covers,
      Bool.and_eq_true,decide_eq_true_eq]
    omega
  have first : zeroRange (GF := GF) lo hi ⊢ Gaps.own [(lo,hi)] := by
    rw [Gaps.own,Gaps.own]
    iintro H
    iframe H
  refine first.trans ?_
  unfold globalsRest remaining status
  iintro H
  icases Gaps.carve tree 64 [(lo,hi)] (by simp [ok]) $$ H with ⟨Htree,H⟩
  icases Gaps.carve _ _ _ found $$ H with ⟨He,Hrest⟩
  icases (Early.block_split tree 56 8 (fun _ => 0)).1 $$ Htree with ⟨Hw,Hflag⟩
  icases (Early.block_split (tree + 56) 4 4 (fun _ => 0)).1 $$ Hflag with ⟨Hf,Hpad⟩
  ihave Hw := Early.zero_words tree 7 $$ Hw
  ihave Hf := Early.zero_word (tree + 56) 4 $$ Hf
  ihave He := Early.zero_word (info + 0x3070) 4 $$ He
  iframe Hw Hf He Hpad Hrest

def globalGaps := remaining startPA endPA globalPA (KA.highPA KA.earlyInfo)

def afterGlobals : IProp GF := globalsRest startPA endPA globalPA (KA.highPA KA.earlyInfo)

theorem split_globals :
    region (GF := GF) startPA (fun _ => 0) size ⊢
      words globalPA 7 (fun _ => 0) ∗ status oncePA 0 ∗ status earlyPA 0 ∗ afterGlobals := by
  have hall : region (GF := GF) startPA (fun _ => 0) size ⊢ zeroRange startPA endPA := by
    rw [zeroRange, show endPA.toNat - startPA.toNat = size by decide +kernel]
    exact cleared_block _ _
  exact hall.trans (split_globals_at (tree := globalPA) (info := KA.highPA KA.earlyInfo)
    KA.valid.physicalSlots)

end M0.Bss
