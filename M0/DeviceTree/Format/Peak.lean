import M0.DeviceTree.Format.Skip

/-! Maximum extra call depth for a node body. Siblings reuse the
same stack frame. Scope labels have no effect on this calculation. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

def peak : List Token → Nat
  | [] => 0
  | ⟨_,.enter _⟩ :: ts => peak ts + 1
  | ⟨_,.leave⟩ :: ts => peak ts - 1
  | ⟨_,.nop⟩ :: ts | ⟨_,.property _ _⟩ :: ts => peak ts

variable {s : Scope} {xs : List Token}

/-- A body includes the closing tag for its own invocation. The first
subsequent token executes one stack frame higher. -/
theorem Body.peak_append (body : Body s xs) (suffix : List Token) :
    peak (xs ++ suffix) = max (peak xs) (peak suffix - 1) := by
  induction body generalizing suffix with
  | close => simp [peak]
  | nop _ ih | property _ _ ih => exact ih suffix
  | child _ _ _ inner tail =>
    rw [List.cons_append,List.append_assoc,peak,peak,inner,inner,tail]
    omega

theorem Body.peak_child {pos : Nat} {name : Name} (body : Body s xs) (suffix : List Token) :
    peak (⟨pos,.enter name⟩ :: (xs ++ suffix)) = max (peak xs+1) (peak suffix) := by
  rw [peak,body.peak_append]
  omega

theorem Body.peak_bound (body : Body s xs) : 2 * peak xs + 1 ≤ xs.length := by
  induction body with
  | close => simp [peak]
  | nop _ ih | property _ _ ih => rw [peak,List.length_cons]; omega
  | child _ inner _ a b =>
    rw [inner.peak_child,List.length_cons,List.length_append]
    omega

open Library

theorem Library.noGap_child {inside siblings : List Token} {pos : Nat} {name : Name}
    (body : Body s inside)
    (ok : firstGap (⟨pos,.enter name⟩ :: (inside ++ siblings)) = none) :
    firstGap inside = none ∧ firstGap siblings = none := by
  rw [firstGap,firstGap_append body] at ok
  cases h : firstGap inside <;> simp [h] at ok ⊢
  exact ok

end M0.Runtime.Fdt.Format
