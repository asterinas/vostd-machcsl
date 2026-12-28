import MachCSL.PteClass
import MachCSL.WpPaging

/-! Ordinary RV64 S-stage mappings with leaves at any level. The PPN in
the PTE is the aligned base. The walk returns a 4 KiB page number for
the requested VPN, even for a larger mapping. -/

namespace MachCSL
open Sail LeanRV64D LeanRV64D.Functions

variable {n : Nat}

/-- Each skipped page-table level contributes nine bits of the VPN. -/
def pageAligned (level : Nat) (base : BitVec 44) : Prop :=
  BitVec.extractLsb' 0 (9 * level) base = 0

instance (level : Nat) (base : BitVec 44) : Decidable (pageAligned level base) := by
  unfold pageAligned
  infer_instance

def pagePpn (level : Nat) (base : BitVec 44) (vpn : BitVec n) : BitVec 44 :=
  BitVec.setWidth 44 (BitVec.extractLsb' (9 * level) (44 - 9 * level) base ++
    BitVec.extractLsb' 0 (9 * level) vpn)

@[simp] theorem pagePpn_zero (base : BitVec 44) (vpn : BitVec n) :
    pagePpn 0 base vpn = base := by
  simp [pagePpn]

def PagingMode.pageOut (m : PagingMode) (level : Nat) (vpn : BitVec m.vpnBits)
    (base : BitVec 44) (pte addr : BitVec 64) : PTW_Output m.width :=
  { m.kptWalkOut (pagePpn level base vpn) pte addr with level := level }

/-- The non-global S-stage fill in Sail. Hashing still uses the original
VPN. Only the tag and the cached physical page base are masked. -/
def pageEntry (level : Nat) (vpn : BitVec n) (ppn : BitVec 44)
    (pte addr : BitVec 64) : TLB_Entry :=
  let mask := ones (n := level * 9)
  { tlbEntryOf 0#16 vpn ppn pte addr with
    levelMask := BitVec.setWidth 47 mask
    vpn := BitVec.signExtend 47 (vpn &&& ~~~BitVec.setWidth n mask)
    ppn := ppn &&& ~~~BitVec.setWidth 44 mask }

@[simp] theorem pageEntry_zero (vpn : BitVec n) (ppn : BitVec 44) (pte addr : BitVec 64) :
    pageEntry 0 vpn ppn pte addr = tlbEntryOf 0#16 vpn ppn pte addr := by
  have h : ones (n := 0) = 0#0 := by decide
  simp [pageEntry, h, tlbEntryOf, sign_extend, Sail.BitVec.signExtend]
  exact and_not_zero_44 ppn

theorem tlb_get_pte_pageEntry (level : Nat) (vpn : BitVec n) (ppn : BitVec 44)
    (pte addr : BitVec 64) :
    tlb_get_pte 8 (pageEntry level vpn ppn pte addr) = pte :=
  tlb_get_pte_tlbEntryOf 0#16 vpn ppn pte addr

/-- Reading a large-page entry reconstructs the offset of the *lookup*
VPN, including when it differs from the VPN that populated the slot. -/
theorem PagingMode.tlb_get_ppn_pageEntry (m : PagingMode) (level : Nat)
    (hl : level ≤ m.rootLevel) (vpn other : BitVec m.vpnBits) (base : BitVec 44)
    (pte addr : BitVec 64) :
    tlb_get_ppn m.width (pageEntry level vpn (pagePpn level base vpn) pte addr) other =
      pagePpn level base other := by
  let e := pageEntry level vpn (pagePpn level base vpn) pte addr
  change BitVec.setWidth 44 (BitVec.setWidth 64 e.ppn |||
    (BitVec.signExtend 64 other &&& BitVec.setWidth 64 e.levelMask)) = _
  have hw : 9 * level ≤ m.vpnBits := by rw [vpnBits_eq]; omega
  rw [BitVec.eq_of_getLsbD_eq_iff]
  intro i hi
  have h47 : i < 47 := by omega
  have h64 : i < 64 := by omega
  simp only [e, pageEntry, pagePpn, ones, sail_ones, Nat.mul_comm level 9,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    hi, h47, h64, decide_true, Bool.true_and]
  by_cases h : i < 9 * level
  · simp [h, show i < m.vpnBits by omega]
  · simp [h]

/-- The slot of a mixed-size mapping retains the original word, including
A/D bits. Only conventional PMA, supervisor, non-global leaves are admitted.
Permission checks and A/D updates are separate operations. -/
structure PageLeaf where
  level : Nat
  addr : BitVec 64
  pte : BitVec 64
  deriving DecidableEq, Repr

def validPage (level : Nat) (pte : BitVec 64) : Bool :=
  !uwkInv pte && !pte_is_non_leaf (uwkFl pte) &&
    (pte &&& 0xffc0000000000030#64) == 0 && decide (pageAligned level (ptePpn pte))

def PageLeaf.physical (l : PageLeaf) (va : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (pagePpn l.level (ptePpn l.pte) (BitVec.extractLsb' 12 52 va) ++
    BitVec.extractLsb' 0 12 va)

/-- Structural walk of an ordinary kernel table supplied as a physical
word map. A pointer must be a plain V-only entry. -/
def walkPage (read : BitVec 64 → BitVec 64) (vpn : BitVec n) :
    Nat → BitVec 44 → Option PageLeaf
  | level, root =>
    let addr := pteAddr root (vpnIdx vpn level)
    let w := read addr
    let l : PageLeaf := ⟨level, addr, w⟩
    if validPage level w then some l
    else match level with
    | 0 => none
    | i+1 => if w = kPtr (ptePpn w) then walkPage read vpn i (ptePpn w) else none

def PagingMode.resolvePage (m : PagingMode) (read : BitVec 64 → BitVec 64)
    (root : BitVec 44) (va : BitVec 64) : Option PageLeaf :=
  if m.canonical va then walkPage read (m.vpnOf va) m.rootLevel root else none

/-- Same tree and physical footprint as the shared-table model. A
childless slot may now contain an aligned leaf at the current level. -/
def PTree.wfPages : Nat → PTree → Prop
  | 0, t => ∀ i, t.kids i = none ∧ (t.ents i = 0#64 ∨ validPage 0 (t.ents i))
  | lvl+1, t => ∀ i, match t.kids i with
    | some c => t.ents i = kPtr c.base ∧ c.wfPages lvl
    | none => t.ents i = 0#64 ∨ validPage (lvl+1) (t.ents i)

private theorem validPage_zero (lvl : Nat) : validPage lvl 0#64 = false := by
  have h : uwkInv 0#64 = true := by decide
  simp [validPage, h]

private theorem validPage_ptr (lvl : Nat) (b : BitVec 44) : validPage lvl (kPtr b) = false := by
  simp [validPage, uwkFl, flags_of_kPtr, nonLeaf_ptr]

private theorem read_slot (lvl : Nat) (w : BitVec 64) (h : w = 0#64 ∨ validPage lvl w) :
    validPage lvl w = !decide (w = 0#64) := by
  by_cases hz : w = 0#64
  · subst w
    simp [validPage_zero]
  · simp [hz, h.resolve_left hz]

/-- Reading physical PTEs agrees with the existing tree walk. The
number of indices left unused in the path is exactly the leaf level. -/
theorem PTree.walkPage_eq (read : BitVec 64 → BitVec 64) (vpn : BitVec n)
    (lvl : Nat) (t : PTree) (hw : t.wfPages lvl)
    (hm : ∀ a v, (a, v) ∈ t.entries lvl → read a = v) :
    walkPage read vpn lvl t.base = (t.walk lvl vpn).map fun (a, w) =>
      ⟨lvl + 1 - (t.path lvl vpn).length, a, w⟩ := by
  induction lvl generalizing t with
  | zero =>
    have hv := read_slot 0 _ (hw (vpnIdx vpn 0)).2
    rw [walkPage, walk, path]
    simp only [hm _ _ (self_mem_entries 0 t _), hv]
    by_cases hz : t.ents (vpnIdx vpn 0) = 0#64 <;> simp [hz]
  | succ lvl ih =>
    have hw' := hw (vpnIdx vpn (lvl+1))
    rw [walkPage, walk, path]
    simp only [hm _ _ (self_mem_entries (lvl+1) t _)]
    cases hk : t.kids (vpnIdx vpn (lvl+1)) with
    | none =>
      rw [hk] at hw'
      have hv := read_slot (lvl+1) _ hw'
      have hz' : (0#64) ≠ kPtr (ptePpn 0#64) := by decide
      by_cases hz : t.ents (vpnIdx vpn (lvl+1)) = 0#64
      · simp [hz, validPage_zero, hz']
      · simp [hv, hz]
    | some c =>
      rw [hk] at hw'
      obtain ⟨hptr, hc⟩ := hw'
      have hp : ptePpn (kPtr c.base) = c.base := ppn_of_kPtr _
      simp only [hptr, validPage_ptr, Bool.false_eq_true, ite_false, hp, ite_true,
        List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact ih c hc fun a v h => hm a v (kid_mem_entries lvl t c _ hk _ h)

end MachCSL
