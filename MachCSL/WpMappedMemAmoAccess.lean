import MachCSL.WpSmodeAu

/-! All explicit AMO accesses with data payloads perform the same
PMP and page-translation checks in Sail. Only the checks may reuse the
AMO swap proof. The actual events must retain the opcode and ordering. -/

namespace MachCSL

variable [platform : Board]

open Sail LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 500000
set_option maxRecDepth 16000

abbrev dataAmo (op : amoop) (aq rl : Bool) : MemoryAccessType mem_payload :=
  .Atomic (op, aq, rl, .Data, .Data)

variable (op : amoop) (aq rl : Bool)

/-- During PMP checking the AMO opcode and ordering bits are irrelevant. -/
theorem pmpCheck_dataAmo (a : physaddr) (n : Nat) (p : Privilege) :
    pmpCheck a n (dataAmo op aq rl) p = pmpCheck a n amoswapAq p := by
  with_unfolding_all rfl

private theorem pte_permission (p : Privilege) (s : TranslationStage) (mxr sum : Bool)
    (f : BitVec 8) (e : BitVec 10) (u : Unit) :
    check_PTE_permission (dataAmo op aq rl) p s mxr sum f e u =
    check_PTE_permission amoswapAq p s mxr sum f e u := by
  with_unfolding_all rfl

private theorem pte_update {n : Nat} (pte : BitVec n) (s : TranslationStage) :
    update_PTE_Bits pte (dataAmo op aq rl) s = update_PTE_Bits pte amoswapAq s := by
  with_unfolding_all rfl

private theorem tr_error (e : PTW_Error) :
    translationException (dataAmo op aq rl) e = translationException amoswapAq e := by
  cases e <;> with_unfolding_all rfl

private theorem pte_write (a : physaddr) (n : Nat) (pte : BitVec (n * 8))
    (s : TranslationStage) (u : Unit) :
    update_and_write_pte a n pte (dataAmo op aq rl) s u =
    update_and_write_pte a n pte amoswapAq s u := by
  simp only [update_and_write_pte, pte_update, tr_error]

private theorem walk (n : Nat) (vpn : BitVec (n - 12)) (p : Privilege) (mxr sum : Bool)
    (base : BitVec (if (n = 32 ∨ n = 34 : Bool) then 22 else 44)) (level : Nat)
    (g : Bool) (s : TranslationStage) (u : Unit) :
    pt_walk n vpn (dataAmo op aq rl) p mxr sum base level g s u =
    pt_walk n vpn amoswapAq p mxr sum base level g s u := by
  induction level generalizing base g with
  | zero =>
    unfold pt_walk
    simp only [tr_error, pte_permission]
    with_unfolding_all rfl
  | succ l ih =>
    unfold pt_walk
    have hl : (↑(l+1) - (1 : Int)).toNat = l := by omega
    simp only [tr_error, pte_permission, hl, ih]

private theorem tlb_hit (n : Nat) (asid vmid vpn p mxr sum i e s u) :
    translate_TLB_hit n asid vmid vpn (dataAmo op aq rl) p mxr sum i e s u =
    translate_TLB_hit n asid vmid vpn amoswapAq p mxr sum i e s u := by
  simp only [translate_TLB_hit, pte_permission, pte_write]

private theorem tlb_miss (n : Nat) (asid vmid base vpn p mxr sum s u) :
    translate_TLB_miss n asid vmid base vpn (dataAmo op aq rl) p mxr sum s u =
    translate_TLB_miss n asid vmid base vpn amoswapAq p mxr sum s u := by
  simp only [translate_TLB_miss, walk, pte_write]

private theorem tr_translate (n : Nat) (asid vmid base vpn p mxr sum s u) :
    translate n asid vmid base vpn (dataAmo op aq rl) p mxr sum s u =
    translate n asid vmid base vpn amoswapAq p mxr sum s u := by
  simp only [translate, tlb_hit, tlb_miss, pte_update]

private theorem tr_stage {m : Nat} (n : Nat) (v : BitVec m) (p s) :
    translate_stage n v (dataAmo op aq rl) p s = translate_stage n v amoswapAq p s := by
  simp only [translate_stage, tr_translate]

private theorem tr_vs (v p) :
    translate_vs_stage v (dataAmo op aq rl) p = translate_vs_stage v amoswapAq p := by
  simp only [translate_vs_stage, tr_stage]

private theorem tr_context (v g e s) :
    build_exception_context v g (dataAmo op aq rl) e s =
    build_exception_context v g amoswapAq e s := by
  simp only [build_exception_context, tr_error]

/-- A supervisor translation for a data AMO uses the same walk, TLB and
fault behavior regardless of the arithmetic operation and memory order. -/
theorem translateAddr_dataAmo (v : virtaddr) :
    translateAddr v (dataAmo op aq rl) .Supervisor =
    translateAddr v amoswapAq .Supervisor := by
  simp only [translateAddr, tr_vs, tr_context, tr_error]
  with_unfolding_all rfl

end MachCSL
