import M0.Runtime.Kspace.Pool.Divide.Preserve

/-! One iteration advances the next-header pointer and decrements s2.
The machine exits precisely when the new order is the requested one. -/
namespace M0.Runtime.Kspace.Pool.Divide.Round.Trace
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Split (Registers Layout Interior right distribute dst spill Keeps)
open Detach (Target)
open Report (Word)
open Identity (assign Assigned identity successor)
open Insertion (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {base : PAddr} {cap : Nat} {b : BootConfig} {s u v : State} {a sp : PAddr} {req i : Nat} {model : Model}
    (h : Trace b s u v a sp req i model base cap)
include h

theorem stable (j : BitVec 5)
    (keep : j ∉ [1,10,11,12,13,14,15,18,22,27] := by decide) :
    (result base b v a i model).regs.get j = s.regs.get j := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
  obtain ⟨r1,r10,r11,r12,r13,r14,r15,r18,r22,r27⟩ := keep
  have old := h.located.keeps j (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨r1,r10,r11,r12,r13,r27⟩)
  refine Eq.trans ?_ ((h.claimed.keeps j r11 r13).trans old)
  simp only [result,tagged,Attach.result,Attach.connected,Attach.counted,Attach.pointed,
    Identity.result,Identity.checked,State.set,RegMap.get,RegMap.set,ite_eq_right r11,
    ite_eq_right r12,ite_eq_right r13,ite_eq_right r14,ite_eq_right r15,ite_eq_right r18,
    ite_eq_right r22]

theorem keeps : Keeps s (result base b v a i model) := by
  intro j keep
  refine h.stable j ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep ⊢
  obtain ⟨r1,_,r10,r11,r12,r13,r14,r15,r18,_,r22,_,_,_,_,r27⟩ := keep
  exact ⟨r1,r10,r11,r12,r13,r14,r15,r18,r22,r27⟩

theorem done (p : Plan b) : Loop b (result base b v a i model) a sp req i (update model a i) base cap :=
  ⟨⟨⟨(h.stable 2).trans h.start.spAt,(h.stable 9).trans h.start.requested,rfl,
      (h.stable 20).trans h.start.cursor,(h.stable 21).trans h.start.unused⟩,
    (h.stable 19).trans h.start.address,rfl,(h.stable 23).trans h.start.page,
    (h.stable 24).trans h.start.method,(h.stable 25).trans h.start.ref,
    (h.stable 26).trans h.start.counter,(h.stable 8).trans h.start.limit⟩,
    h.data p,h.start.layout,h.saved p⟩

end M0.Runtime.Kspace.Pool.Divide.Round.Trace

namespace M0.Runtime.Kspace.Pool.Divide.Round
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open FrameAllocator.Lists (Model)
open Split (Keeps)
open Detach (Target)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

theorem run (src : Target) [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {base : PAddr} {cap : Nat} {b : BootConfig} {s : State} {a sp : PAddr} {req i : Nat} {model : Model}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (access : Mapped.Access cpu cfg K)
    (dyn : ∀ {x}, Slot.Frame b x → ∀ j, j < 8 →
      Claim.Dynamic cpu cfg K (Slot.va x j) (Slot.pa b x j))
    (start : Loop b s a sp req (i+1) model base cap) (le : req ≤ i) :
    ∃ t, Binary.path phys K cpu cfg (loopPC src) (s.own cpu) (roundRows src) (Attach.target src req i) (t.own cpu) ∧
      Loop b t a sp req i (update model a i) base cap ∧ Keeps s t ∧ Effect b a sp i (i+1) s.mem t.mem base := by
  obtain ⟨u,locate,loc⟩ := Locate.run src cpu hc bank p access (dyn start.interior.frame 2 (by decide)) start
  have ready := ClaimRight.ready p start loc
  have right := dyn ready.frame
  obtain ⟨v,claim,claimed⟩ := ClaimRight.run src cpu hc p access right ready
  have trace : Trace b s u v a sp req i model base cap := ⟨start,le,loc,claimed⟩
  have id := Identity.run src cpu hc bank access (right 7 (by decide)) (trace.ready p)
  have tail := Attach.run src cpu hc bank access right (trace.attach p)
  exact ⟨_,((locate.append claim).append id).append tail,trace.done p,trace.keeps,trace.effect p⟩

end M0.Runtime.Kspace.Pool.Divide.Round
