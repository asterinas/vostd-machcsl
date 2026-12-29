import M0.Boot.PostFdt.CompareExchange

/-! Specialization for a zero-to-one transition in the kernel image. -/
namespace M0.Rust.PostFdt
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

structure Exchange extends CAS where
  range : 0xffffffff80200000 ≤ va.toNat ∧ va.toNat < 0xffffffff80400000 ∧ phys va = pa :=
    by decide +kernel
  ram : kernelWindow.contains pa width := by decide +kernel

namespace Exchange
variable (e : Exchange) (r : RegMap)

def midOK := e.compareOK r 0 1
def supplied := e.provided r 1

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem acquire [BootWindow] (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (hs : r.get e.src = e.va) (hm : e.midOK r) (hv : e.supplied r := by left; rfl) :
    path (GF := GF) cpu c e.start iprop(gprFile cpu r ∗ e.slot 0)
      e.code (e.back.npc (e.sc.npc e.store))
      iprop(gprFile cpu (e.regs r 0 0) ∗ e.slot 1) := by
  have hz : BitVec.signExtend 64 (0 : BitVec (8 * e.width)) = (0 : Addr) := by
    rcases e.supported with h | h <;> rw [h] <;> rfl
  have h1 : BitVec.extractLsb' 0 (8 * e.width) (1 : Addr) = (1 : BitVec (8 * e.width)) := by
    rcases e.supported with h | h <;> rw [h] <;> rfl
  have status := e.toCAS.run r 0 1 cpu c hc (Access.boot cpu hc) (BootWindow.ram e.ram)
    (translate cpu hc _ _ _ (Or.inr (Or.inl rfl)) e.range)
    (translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inl rfl))) e.range) hs hm hv
  rw [hz,h1] at status
  exact status

end Exchange
end M0.Rust.PostFdt
