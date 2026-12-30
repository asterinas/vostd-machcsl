import M0.Runtime.Kspace.Refill.Transfer
import M0.Runtime.Kspace.Pool.Transfer.Pools.Link
import M0.Runtime.Kspace.Pool.Transfer.Eval.Boot

/-! The transfer scheduler is derived from the actual drained lists
after the first request. A zero transfer retains those lists exactly. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r q : RegMap} {m n : Memory}
open Iris
open Pool.Transfer.Pools (View initial)

def Settlement (b : BootConfig) (s t : State) (y : View) : Prop :=
  if (inputs b).move = some true then Pool.Transfer.Pools.Post b (current b) s t depth y
  else t = s ∧ y = initial (current b)

namespace Settlement
variable {y : View} {old : PAddr} (h : Settlement b s t y)
include h

theorem client (prev : Client b r q old s) : Client b r q old t := by
  unfold Settlement at h
  split at h
  · exact prev.transferred h
  · exact h.1.symm ▸ prev

theorem shape : Shape s.mem t.mem := by
  unfold Settlement at h
  split at h
  · exact h.effect.toShape
  · rw [h.1]; exact .refl _

theorem stored (prev : Receipt b s) : Pool.Local.Stored b t.mem Pool.Local.primary y.g y.l := by
  unfold Settlement at h
  split at h
  · exact h.stored
  · rw [h.1,h.2]; exact Pool.Local.initial prev.stored prev.localEmpty

theorem shared {a n x} (word : Word s.mem a n x)
    (ok : Pool.Transfer.Pools.Shared a n := by decide +kernel) : Word t.mem a n x := by
  unfold Settlement at h
  split at h
  · exact h.shared word ok
  · rw [h.1]; exact word

theorem copy (prev : Receipt b s) {a : PAddr} (frame : Slot.Frame b a)
    (inBlock : allocated b a.toNat) : Lists.Copy b s.mem t.mem a := by
  unfold Settlement at h
  split at h
  · exact h.copy frame (fun yes => ((prev.remaining _).mp yes).2 inBlock)
  rw [h.1]
  exact fun word _ => word

end Settlement

theorem settle [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (src : Source img b s) (h : Result img b s u) (ordinary : ¬ recursive b)
    (ra : u.regs.get 1 = Pool.BalanceCall.returnPC) :
    ∃ y t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (balanceTarget b)
      (u.own cpu) Pool.Transfer.Pools.rows Pool.BalanceCall.returnPC (t.own cpu) ∧
      Settlement b u t y := by
  by_cases move : (inputs b).move = some true
  · have ready := transferReady h p src cov ordinary move
    obtain ⟨_,supply⟩ := src.supply
    have init := Pool.Transfer.Pools.Initial.boot p supply cov src.published.stored
      (k := 3) (by decide) ready.stored.toBuckets
    obtain ⟨y,t,path,done⟩ := Pool.Transfer.Pools.complete (rsw := rsw) cpu hc bank p cov ram
      ready init
    have target : jumpPc (u.regs.get 1) = Pool.BalanceCall.returnPC := by rw [ra]; kernel_rfl
    rw [target] at path
    rw [balanceTarget,ite_eq_left move]
    exact ⟨y,t,path,by rw [Settlement,ite_eq_left move]; exact done⟩
  rw [balanceTarget,ite_eq_right move]
  exact ⟨initial (current b),u,Replay.Program.embedTransition (Binary.done cpu _ _ _)
    (List.nil_subset _),by rw [Settlement,ite_eq_right move]; exact ⟨rfl,rfl⟩⟩

end M0.Runtime.Kspace.Refill
