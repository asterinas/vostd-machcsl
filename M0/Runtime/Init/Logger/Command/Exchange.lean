import M0.Boot.PostFdt.PostFdtExchange
import M0.Code.InitImage

/-! Acquire the command-line Once cell. The retrying LR/SC loop changes
only the low status byte. Its address is naturally word-aligned. -/
namespace M0.Rust.PostFdt.Exchange
open MachCSL LeanRV64D M0.Bare M0.Mapped

/-- A zero-to-one masked update may use different scratch registers at
each call site. The ELF rows must still establish the full execution
equation for arbitrary scratch contents on every retry. -/
theorem masked (e : Exchange) (q : RegMap)
    (trace : ∀ x y : Addr, let a := (e.regs q x y).set e.old 0
      Mapped.run (e.lr.npc e.start) ⟨a, []⟩ e.middle =
        some (e.store, ⟨(((a.set e.tmp 0).set e.tmp 1).set e.tmp 1).set e.tmp 1, []⟩))
    (ht : e.tmp ≠ e.old := by decide) (hp : e.payload = e.tmp := by rfl) :
    e.midOK q := by
  intro x y
  have hz : BitVec.signExtend 64 (0 : BitVec (8 * e.width)) = (0 : Addr) := by
    rcases e.supported with h | h <;> rw [h] <;> rfl
  have h := trace x y
  simp only [CAS.regs, RegMap.set_set_same] at h
  rw [RegMap.set_comm _ e.tmp e.old _ _ ht, RegMap.set_set_same, RegMap.set_set_same] at h
  rw [hz, CAS.ready, ite_eq_left hp, CAS.regs, RegMap.set_comm _ e.tmp e.old _ _ ht,
    RegMap.set_set_same]
  exact h

end M0.Rust.PostFdt.Exchange

namespace M0.Logger.Command
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def pa := KA.highPA KA.cmdOnce
def exchangeRows : Switch.Code :=
  rv_code% KA.initSnapshot [(rv_pc% KA.cmdSlow [11]), (rv_pc% KA.cmdSlow [19])]

def ex : Exchange where
  start := rv_pc% KA.cmdSlow [11]
  lr := exchangeRows[0].2
  middle := (exchangeRows.drop 1).take 5
  store := rv_pc% KA.cmdSlow [17]
  sc := exchangeRows[6].2
  back := exchangeRows[7].2
  src := 10
  old := 15
  tmp := 16
  off := 8164
  va := KA.cmdOnce
  pa := pa

theorem mask (r : RegMap) : ex.midOK ((r.set 13 255).set 14 1) :=
  ex.masked _ (by intros; rfl)

end M0.Logger.Command
