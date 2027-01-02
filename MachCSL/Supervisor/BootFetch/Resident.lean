import MachCSL.Supervisor.BootFetch.Translate

/-! After a full fence, keep an upper bound on the set of resident
S-stage entries. An access through any one of those mappings preserves
all other lookup guarantees, even when two VPNs hash to the same slot. -/
namespace MachCSL.BootFetch
open Sail LeanRV64D LeanRV64D.Functions

def Resident (m : PagingMode) (path : OwnedPath) (D : BitVec 1 → Prop)
    (mapped : BitVec m.vpnBits → BitVec 44 → Prop) (tlb : Tlb) : Prop :=
  ∀ i : Fin 64, ∀ e, tlb[i.val] = some e → e.stage = .S_Stage →
    ∃ vpn ppn d, mapped vpn ppn ∧ D d ∧ e = entry vpn ppn d (path.addr vpn 0)

variable {m : PagingMode} {path : OwnedPath} {D : BitVec 1 → Prop} {d : BitVec 1} {tlb : Tlb}
    {mapped : BitVec m.vpnBits → BitVec 44 → Prop} {vpn : BitVec m.vpnBits} {ppn : BitVec 44}

theorem Resident.filled (ok : Resident m path D mapped tlb) (p : mapped vpn ppn) (hd : D d) :
    Resident m path D mapped (fill tlb vpn ppn d (path.addr vpn 0)) := by
  intro i e atSlot stage
  rw [fill,vectorUpdate,Vector.getElem_set! i.isLt] at atSlot
  split at atSlot
  · exact ⟨vpn,ppn,d,p,hd,Option.some.inj atSlot.symm⟩
  exact ok i e atSlot stage

theorem Resident.mixed (ok : Resident m path D mapped tlb)
    (uniq : ∀ p, mapped vpn p → p = ppn) :
    ∃ dc, Mixed m vpn ppn dc (path.addr vpn 0) tlb := by
  by_cases found : ∃ e, tlb[tlbHash vpn]'(tlbHash_lt vpn) = some e ∧
      match_TLB_Entry e 0#16 0#14 (BitVec.signExtend 47 vpn) .S_Stage = true
  case neg =>
    exact ⟨0,fun e atSlot hit => (found ⟨e,atSlot,hit⟩).elim⟩
  obtain ⟨e,atSlot,hit⟩ := found
  have stage : e.stage = .S_Stage := by
    simp only [match_TLB_Entry,Bool.and_eq_true] at hit
    have eq := hit.2.2
    cases h : e.stage <;> rw [h] at eq <;> first | rfl | contradiction
  obtain ⟨v,p,d,known,_,rfl⟩ := ok ⟨_,tlbHash_lt vpn⟩ e atSlot stage
  have matchEntry : match_TLB_Entry (entry v p d (path.addr v 0)) 0#16 0#14
      (BitVec.signExtend 47 vpn) .S_Stage = decide (vpn = v) := by
    simpa [entry,match_TLB_Entry,tlbEntryOf,sign_extend,Sail.BitVec.signExtend] using
      m.match_tlbEntryOf v vpn p (word p 1 d) (path.addr v 0)
  rw [matchEntry,decide_eq_true_eq] at hit
  subst v
  have eq := uniq _ known
  subst p
  refine ⟨d,?_⟩
  intro ent same _
  exact .inl (Option.some.inj (same.symm.trans atSlot))

end MachCSL.BootFetch
