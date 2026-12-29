import M0.Runtime.Metadata.Borrow.Index.Proof
import M0.Runtime.Metadata.Borrow.Setup.Link

/-! The tracked-start pointer and the linear root alias come from the
loop setup. Neither the count store nor the locals touch the captured
pointee in the caller's frame. -/
namespace M0.Runtime.Metadata.Borrow.Index
open MachCSL M0.Early M0.Mapped Allocation Iris
open FrameMeta (metaSP)
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 720000

variable {s t u : State} {n base p start root : PAddr}

theorem savedPtr (h : Setup.Post t u base p) (tracked : Read imageBank u.mem p 8 start) :
    Ready u p start (t.regs.get 9) := by
  have sp : u.regs.get 2 = t.regs.get 2 := by rw [h.regs]; rfl
  refine ⟨?_,tracked,?_,by rw [h.regs]; rfl,by rw [h.regs]; rfl⟩
  · rw [sp]
    exact h.saved (t.regs.get 2 + 64,p) (List.mem_of_getElem? (i := 5) rfl)
  rw [sp]
  exact h.saved (t.regs.get 2 + 56,t.regs.get 9 + Setup.direct)
    (List.mem_of_getElem? (i := 6) rfl)

theorem untouched {a x : PAddr} (sp : s.regs.get 2 = metaSP + (-224))
    (old : Read imageBank s.mem a 8 x) (h : Capture.Post s t n) (setup : Setup.Post t u base p)
    (first : apart (physical (metaSP + (-224) + 48)) 8 (physical a) 8 := by decide +kernel)
    (rest : apart (physical (metaSP + (-224) + 8)) 96 (physical a) 8 := by decide +kernel) :
    Read imageBank u.mem a 8 x := by
  have w := h.writes
  rw [sp] at w
  have v := setup.footprint (show t.regs.get 2 = metaSP + (-224) by rw [h.regs]; exact sp)
  exact ⟨old.1,v.keep (w.keep old.2 first) rest⟩

theorem afterSetup (sp : s.regs.get 2 = metaSP + (-224)) (page : s.regs.get 9 = root)
    (tracked : Read imageBank s.mem (metaSP+16) 8 start) (h : Capture.Post s t n)
    (setup : Setup.Post t u base (metaSP+16)) : Ready u (metaSP+16) start root := by
  have rootEq : t.regs.get 9 = root := by rw [h.regs]; exact page
  rw [← rootEq]
  exact savedPtr setup (untouched sp tracked h setup)

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s p start root) :
    (contract (GF := GF) cpu s start root).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end M0.Runtime.Metadata.Borrow.Index
