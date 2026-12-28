import MachCSL.Superpage

/-! Shared kernel tables use ordinary, non-global RX and RW leaves at
any legal level. The table and A/D history retain the raw PPN. The
published mapping gives each VPN its own effective 4 KiB page number. -/

namespace MachCSL
open Sail LeanRV64D LeanRV64D.Functions

/-- Keep the kernel permission discipline also at intermediate levels.
At level zero use the original 4 KiB shape verbatim. -/
def PTree.wfKPages : Nat → PTree → Prop
  | 0, t => t.wf 0
  | lvl+1, t => ∀ i, match t.kids i with
    | some c => t.ents i = kPtr c.base ∧ c.wfKPages lvl
    | none => t.ents i = 0#64 ∨ ∃ ppn perm a d,
        t.ents i = kLeaf ppn perm a d ∧ pageAligned (lvl+1) ppn

theorem PTree.wf.wfKPages {lvl : Nat} {t : PTree} (hw : t.wf lvl) : t.wfKPages lvl := by
  induction lvl generalizing t with
  | zero => exact hw
  | succ i ih =>
    intro j
    have hj := hw j
    cases hk : t.kids j with
    | none => rw [hk] at hj; exact Or.inl hj
    | some c => rw [hk] at hj; exact ⟨hj.1, ih hj.2⟩

/-- Physical page advertised to clients of the shared mapping. -/
def PagingMode.kptPpn (m : PagingMode) (t : PTree) (vpn : BitVec m.vpnBits)
    (base : BitVec 44) : BitVec 44 :=
  pagePpn (t.leafLevel m.rootLevel vpn) base vpn

def PagingMode.kptEntry (m : PagingMode) (t : PTree) (vpn : BitVec m.vpnBits)
    (base : BitVec 44) (pte addr : BitVec 64) : TLB_Entry :=
  pageEntry (t.leafLevel m.rootLevel vpn) vpn (m.kptPpn t vpn base) pte addr

/-- Cache the VPN that filled the slot. A later hit may use another VPN
in the same large page. The A/D bits need not track concurrent writes. -/
def PagingMode.kptTlbOk (m : PagingMode) (t : PTree) (tlb : Tlb) : Prop :=
  ∀ (i : Nat) (hi : i < 2 ^ 6) (ent : TLB_Entry), tlb[i] = some ent →
    ∃ (vpn : BitVec m.vpnBits) (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (a d a' d' : BitVec 1),
      tlbHash vpn = i ∧ t.walk m.rootLevel vpn = some (addr, kLeaf ppn perm a d) ∧
      ent = m.kptEntry t vpn ppn (kLeaf ppn perm a' d') addr

theorem PagingMode.kptTlbOk_reset (m : PagingMode) (t : PTree) : m.kptTlbOk t (vectorInit none) := by
  intro i hi ent h
  simp [vectorInit] at h

theorem PagingMode.kptTlbOk_write (m : PagingMode) (t : PTree) (tlb : Tlb)
    (hok : m.kptTlbOk t tlb) (vpn : BitVec m.vpnBits)
    (addr : BitVec 64) (ppn : BitVec 44) (perm : KPerm) (a d a' d' : BitVec 1)
    (hw : t.walk m.rootLevel vpn = some (addr, kLeaf ppn perm a d)) :
    m.kptTlbOk t (vectorUpdate tlb (tlbHash vpn)
      (some (m.kptEntry t vpn ppn (kLeaf ppn perm a' d') addr))) := by
  intro i hi ent h
  rw [vectorUpdate, Vector.getElem_set! hi] at h
  split at h
  · rename_i heq
    exact ⟨vpn, addr, ppn, perm, a, d, a', d', heq, hw, (Option.some.inj h).symm⟩
  · exact hok i hi ent h

end MachCSL
