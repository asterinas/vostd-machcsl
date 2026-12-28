import MachCSL.WpSmodeAu

/-! Lifting access-specific permission checks through the full Sail
page walk and TLB. This only replaces translations. The memory events
still carry the actual access type, ordering, and reservation flags. -/

namespace MachCSL

variable [platform : Board]

open Sail LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 750000
set_option maxRecDepth 16000

/-- Translation equivalence for supervisor-mode data accesses. -/
structure SameTranslation (src dst : MemoryAccessType mem_payload) : Prop where
  permission : ∀ p s mxr sum f e u,
    check_PTE_permission src p s mxr sum f e u = check_PTE_permission dst p s mxr sum f e u
  update : ∀ {n : Nat} (pte : BitVec n) s,
    update_PTE_Bits pte src s = update_PTE_Bits pte dst s
  error : ∀ e, translationException src e = translationException dst e
  shadow : is_shadow_stack_access src = is_shadow_stack_access dst
  svukte : ∀ mode, is_svukte_qualified src .Supervisor mode = is_svukte_qualified dst .Supervisor mode

namespace SameTranslation

variable {src dst : MemoryAccessType mem_payload} (h : SameTranslation src dst)

include h

private theorem pte_write (a : physaddr) (n : Nat) (pte : BitVec (n * 8))
    (s : TranslationStage) (u : Unit) :
    update_and_write_pte a n pte src s u =
    update_and_write_pte a n pte dst s u := by
  simp only [update_and_write_pte, h.update, h.error]

private theorem walk (n : Nat) (vpn : BitVec (n - 12)) (p : Privilege) (mxr sum : Bool)
    (base : BitVec (if (n = 32 ∨ n = 34 : Bool) then 22 else 44)) (level : Nat)
    (g : Bool) (s : TranslationStage) (u : Unit) :
    pt_walk n vpn src p mxr sum base level g s u =
    pt_walk n vpn dst p mxr sum base level g s u := by
  induction level generalizing base g with
  | zero =>
    unfold pt_walk
    have hl : ((0 : Nat) >b 0) = false := by decide
    simp only [h.error, h.permission, hl, Bool.false_eq_true, ↓reduceIte]
  | succ l ih =>
    unfold pt_walk
    have hl : (↑(l+1) - (1 : Int)).toNat = l := by omega
    simp only [h.error, h.permission, hl, ih]

private theorem tlb_hit (n : Nat) (asid vmid vpn p mxr sum i e s u) :
    translate_TLB_hit n asid vmid vpn src p mxr sum i e s u =
    translate_TLB_hit n asid vmid vpn dst p mxr sum i e s u := by
  simp only [translate_TLB_hit, h.permission, pte_write h]

private theorem tlb_miss (n : Nat) (asid vmid base vpn p mxr sum s u) :
    translate_TLB_miss n asid vmid base vpn src p mxr sum s u =
    translate_TLB_miss n asid vmid base vpn dst p mxr sum s u := by
  simp only [translate_TLB_miss, walk h, pte_write h]

private theorem tr_translate (n : Nat) (asid vmid base vpn p mxr sum s u) :
    translate n asid vmid base vpn src p mxr sum s u =
    translate n asid vmid base vpn dst p mxr sum s u := by
  simp only [translate, tlb_hit h, tlb_miss h, h.update]

private theorem tr_stage {m : Nat} (n : Nat) (v : BitVec m) (p s) :
    translate_stage n v src p s = translate_stage n v dst p s := by
  simp only [translate_stage, tr_translate h]

private theorem tr_vs (v p) :
    translate_vs_stage v src p = translate_vs_stage v dst p := by
  simp only [translate_vs_stage, tr_stage h]

private theorem tr_context (v g e s) :
    build_exception_context v g src e s =
    build_exception_context v g dst e s := by
  simp only [build_exception_context, h.error]

theorem address (v : virtaddr) :
    translateAddr v src .Supervisor = translateAddr v dst .Supervisor := by
  have hp : ((Privilege.Supervisor == Privilege.VirtualSupervisor) ||
      (Privilege.Supervisor == Privilege.VirtualUser)) = false := by rfl
  simp only [translateAddr, tr_vs h, tr_context h, h.error, h.shadow, h.svukte,
    hp, show LeanRV64D.not false = true by rfl, Bool.false_eq_true, ↓reduceIte]

end SameTranslation

end MachCSL
