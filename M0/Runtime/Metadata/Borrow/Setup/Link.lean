import M0.Runtime.Metadata.Borrow.Setup.Proof
import M0.Runtime.Metadata.Borrow.Walk.Link

/-! Instantiate setup from the restored closure and the live stack.
All concrete stack bounds and disjointness checks are internal. -/
namespace M0.Runtime.Metadata.Borrow.Setup
open MachCSL M0.Early M0.Mapped Allocation Iris
open FrameMeta (metaSP)
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 750000

variable {s t : State} {base start n sp env : PAddr}

theorem readyAt (ptr : s.regs.get 2 = sp) (closure : s.regs.get 8 = env)
    (space : Walk.StackSpace s.mem)
    (basePtr : Read imageBank s.mem (env+8) 8 base)
    (startPtr : Read imageBank s.mem (env+16) 8 start)
    (bounds : (locations sp).all (fun v => decide (legal v 8 imageBank = true ∧
      (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical v) 8 = true)) =
      true := by decide +kernel)
    (sep : ((env+8) :: (env+16) :: locations sp).Pairwise disjoint := by decide +kernel) :
    Ready s base start := by
  refine ⟨by rw [closure]; exact basePtr,by rw [closure]; exact startPtr,?_,?_⟩
  · intro p hp
    change p ∈ locations (s.regs.get 2) at hp
    rw [ptr] at hp
    obtain ⟨ok,hit⟩ := of_decide_eq_true (List.all_eq_true.mp bounds p hp)
    exact ⟨ok,space hit⟩
  rw [ptr,closure]
  exact sep

theorem afterCapture (ptr : s.regs.get 2 = metaSP + (-224))
    (closure : s.regs.get 8 = metaSP + 88) (space : Walk.StackSpace s.mem)
    (basePtr : Read imageBank s.mem (metaSP+96) 8 base)
    (startPtr : Read imageBank s.mem (metaSP+104) 8 start) (h : Capture.Post s t n) :
    Ready t base start := by
  have w := h.writes
  rw [ptr] at w
  have sp : t.regs.get 2 = metaSP + (-224) := by rw [h.regs]; exact ptr
  have env : t.regs.get 8 = metaSP + 88 := by rw [h.regs]; exact closure
  exact readyAt sp env (fun hit => w.has (space hit))
    ⟨basePtr.1,w.keep basePtr.2 (by decide +kernel)⟩
    ⟨startPtr.1,w.keep startPtr.2 (by decide +kernel)⟩

theorem Post.footprint (h : Post s t base start) (ptr : s.regs.get 2 = sp)
    (bounds : (locations sp).all (fun v => decide (
      (physical (sp+8)).toNat ≤ (physical v).toNat ∧
      (physical v).toNat + 8 ≤ (physical (sp+8)).toNat + 96)) = true := by decide +kernel) :
    Writes s.mem t.mem (physical (sp+8)) 96 := by
  refine ⟨h.shape,?_⟩
  intro a k v old sep
  apply h.keep old
  rw [ptr]
  intro p hp
  have inside := of_decide_eq_true (List.all_eq_true.mp bounds p hp)
  unfold apart at *
  omega

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s base start) :
    (contract (GF := GF) cpu s base start).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end M0.Runtime.Metadata.Borrow.Setup
