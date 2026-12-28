import M0.Code.Linked
import MachCSL.KCtx

/-! Register conditions carried across boot stages. The caller chooses
the observed registers. A callee can prove preservation by saving and
restoring a register even when it writes that register internally. -/
namespace M0
open MachCSL

def PreservesRegs (ks : List (BitVec 5)) (before after : RegMap) : Prop :=
  ∀ k ∈ ks, after.get k = before.get k

theorem PreservesRegs.refl (ks : List (BitVec 5)) (r : RegMap) : PreservesRegs ks r r :=
  fun _ _ => rfl

theorem PreservesRegs.trans {ks : List (BitVec 5)} {a b c : RegMap}
    (h : PreservesRegs ks a b) (g : PreservesRegs ks b c) : PreservesRegs ks a c :=
  fun k hk => (g k hk).trans (h k hk)

def bootGP (r : RegMap) : Prop := r.get 3 = KA.cpuLocal

theorem bootGP.of_preserved {s t : RegMap} (hs : bootGP s) {ks : List (BitVec 5)}
    (keep : PreservesRegs ks s t) (hk : 3 ∈ ks) : bootGP t :=
  (keep 3 hk).trans hs

end M0
