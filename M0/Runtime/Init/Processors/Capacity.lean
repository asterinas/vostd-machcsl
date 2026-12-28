import M0.Layout.BootConfig

/-! The dense hart numbers used by the M0 boot convention. A
capacity proof does not establish that secondary harts were started. -/
namespace M0.BootConfig.SupportedBy
open MachCSL

variable {b : BootConfig} {m : MachineConfig}

/-- Embed the advertised indices in the machine's hart type. -/
def hart (h : b.SupportedBy m) (i : Fin b.harts) : Fin m.harts :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt h.harts⟩

theorem hart_injective (h : b.SupportedBy m) {i j : Fin b.harts}
    (he : h.hart i = h.hart j) : i = j :=
  Fin.ext (congrArg (fun x : Fin m.harts => x.val) he)

theorem count_eq (h : b.SupportedBy m) (hm : m.harts < 2^64)
    {v : BitVec 64} (hv : v = BitVec.ofNat 64 b.harts) :
    v.toNat = b.harts := by
  rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.harts hm)]

end M0.BootConfig.SupportedBy
