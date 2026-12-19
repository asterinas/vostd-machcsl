import LeanRV64D.PlatformHooks

/-! V2 reservation updates are handled by the MachCSL memory events.
The platform's matching and validity predicates remain opaque. -/
namespace LeanRV64D

theorem load_reservation_term (a : physaddrbits) (w : Nat) :
    load_reservation a w = (pure () : SailM Unit) := rfl

theorem cancel_reservation_term : cancel_reservation () = (pure () : SailM Unit) := rfl

end LeanRV64D
