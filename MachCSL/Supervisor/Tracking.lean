import MachCSL.Supervisor.Translate
import MachCSL.WpBootDual

/-! A 4 KiB fill may share a TLB hash with a bootstrap leaf. At
ASID zero, matching the VPN remains exact even for a global fill. -/
namespace MachCSL
open Sail LeanRV64D LeanRV64D.Functions

variable {m : PagingMode} {a b : BootMapping m} {tlb : Tlb}
    {other : BitVec m.vpnBits → TLB_Entry → Prop}
    {vpn : BitVec m.vpnBits} {acc : MemoryAccessType mem_payload}

theorem SupervisorLeaf.match_entry (l : SupervisorLeaf) (m : PagingMode)
    (vpn q : BitVec m.vpnBits) (ac dc : BitVec 1) (addr : BitVec 64) :
    match_TLB_Entry (l.entry vpn ac dc addr) 0#16 0#14
      (BitVec.signExtend 47 q) .S_Stage = decide (q = vpn) := by
  have base := m.match_tlbEntryOf vpn q l.ppn (l.word ac dc) addr
  simpa [entry,match_TLB_Entry,tlbEntryOf,sign_extend,Sail.BitVec.signExtend] using base

theorem BootMapping.Tracked.weaken (h : a.Tracked b other tlb)
    {nextRule : BitVec m.vpnBits → TLB_Entry → Prop}
    (implies : ∀ q e, other q e → nextRule q e) : a.Tracked b nextRule tlb :=
  ⟨h.1,fun q e slot hit ha hb => implies q e (h.2 q e slot hit ha hb)⟩

private theorem BootMapping.otherFill (l : SupervisorLeaf)
    (h : a.ok tlb) (le : a.leaf ≤ m.rootLevel)
    (away : vpnIdx vpn m.rootLevel ≠ vpnIdx a.vpn m.rootLevel)
    (ac dc : BitVec 1) (addr : BitVec 64) :
    a.ok (l.fill tlb vpn ac dc addr) := by
  intro q idx e slot hit
  rw [SupervisorLeaf.fill,vectorUpdate,Vector.getElem_set! (tlbHash_lt q)] at slot
  split at slot
  · obtain rfl := Option.some.inj slot
    rw [SupervisorLeaf.match_entry,decide_eq_true_eq] at hit
    subst q
    exact (away (idx _ le (Nat.le_refl _)).symm).elim
  exact h q idx e slot hit

theorem BootMapping.Tracked.after {l : SupervisorLeaf} {addr : BitVec 64}
    {ac dc ac' dc' : BitVec 1} {tlb' : Tlb} (h : a.Tracked b other tlb)
    (disjoint : a.Disjoint b)
    (first : vpnIdx vpn m.rootLevel ≠ vpnIdx a.vpn m.rootLevel)
    (second : vpnIdx vpn m.rootLevel ≠ vpnIdx b.vpn m.rootLevel)
    (newHit : other vpn (l.entry vpn ac' dc' addr))
    (effect : l.Effect vpn addr acc ac dc tlb ac' dc' tlb') :
    a.Tracked b other tlb' := by
  rcases effect with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · exact h
  obtain ⟨_,ha,hb,le,_⟩ := disjoint
  refine ⟨⟨otherFill l h.1.1 (Nat.le_trans ha le) first _ _ _,
    otherFill l h.1.2 (Nat.le_trans hb le) second _ _ _⟩,?_⟩
  intro q e slot hit da db
  rw [SupervisorLeaf.fill,vectorUpdate,Vector.getElem_set! (tlbHash_lt q)] at slot
  split at slot
  · obtain rfl := Option.some.inj slot
    rw [SupervisorLeaf.match_entry,decide_eq_true_eq] at hit
    exact hit.symm ▸ newHit
  exact h.2 q e slot hit da db

end MachCSL
