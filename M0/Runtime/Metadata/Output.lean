import M0.Runtime.Metadata.Lock

/-! The serial AMO writes exactly 0x102. The normalized table, its
status word, and all saved stack values survive the lock acquisition. -/
namespace M0.Runtime.Metadata
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize M0.Rust.PostFdt Report

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {b : BootConfig} {m : Memory} {xs ys vs : Bytes}

theorem serial : Word (work xs ys vs) Rust.serialPA 4 2 := by
  apply containsWord (disjoint _ _ _)
  simp only [work,fixed,List.mem_cons,List.not_mem_nil,or_false]
  exact .inr (.inr (.inr (.inr (.inr (.inr trivial)))))

theorem serialLocked : Word (acquire (work xs ys vs)) Rust.serialPA 4 0x102 :=
  Allocation.same ⟨2,serial⟩ _

theorem live : Word (acquire (work xs ys vs)) earlyPA 4 2 := by
  apply Allocation.other _ (by decide +kernel)
  apply containsWord (disjoint _ _ _)
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem lockedRegions (h : encodes (Early.slice vs 0x38) (layoutFor b).regions) :
    Report.Regions b (acquire (work xs ys vs)) := by
  have eq := View.shape (Allocation.write_ok (serial (xs := xs) (ys := ys) (vs := vs)) 0x102)
  have sep : View.separated (acquire (work xs ys vs)) := by
    unfold View.separated acquire
    rw [eq]
    exact disjoint _ _ _
  refine (regions_iff sep (vs := vs) ?_).mpr h
  have here : table vs ∈ acquire (work xs ys vs) := by
    have h0 : (Span.mk lower 0x1a8 xs).covers Rust.serialPA 4 ≠ true := by
      change (Span.mk lower 0x1a8 (fun _ => 0)).covers Rust.serialPA 4 ≠ true
      decide +kernel
    have h1 : (Span.mk savePA 0x28 ys).covers Rust.serialPA 4 ≠ true := by
      change (Span.mk savePA 0x28 (fun _ => 0)).covers Rust.serialPA 4 ≠ true
      decide +kernel
    have h2 : (table vs).covers Rust.serialPA 4 ≠ true := by
      change (table (fun _ => 0)).covers Rust.serialPA 4 ≠ true
      decide +kernel
    rw [acquire,work,Allocation.put,ite_eq_right h0,Allocation.put,ite_eq_right h1,
      fixed,Allocation.put,ite_eq_right h2]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨_,here,View.Subspan.refl _⟩

theorem lockedStack (h : Report.Stack b m) : Report.Stack b (acquire m) := by
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16⟩ := h
  refine ⟨Allocation.other w0 ?_ _, Allocation.other w1 ?_ _, Allocation.other w2 ?_ _,
    Allocation.other w3 ?_ _, Allocation.other w4 ?_ _, Allocation.other w5 ?_ _,
    Allocation.other w6 ?_ _, Allocation.other w7 ?_ _, Allocation.other w8 ?_ _,
    Allocation.other w9 ?_ _, Allocation.other w10 ?_ _, Allocation.other w11 ?_ _,
    Allocation.other w12 ?_ _, Allocation.other w13 ?_ _, Allocation.other w14 ?_ _,
    Allocation.other w15 ?_ _, Allocation.other w16 ?_ _⟩
  all_goals decide +kernel

end M0.Runtime.Metadata
