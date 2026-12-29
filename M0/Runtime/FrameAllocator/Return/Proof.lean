import M0.Code.Advance
import M0.Runtime.FrameAllocator.Return.Spec
import M0.Runtime.FrameAllocator.Take.Save
import M0.Runtime.Metadata.Borrow.Finish.Proof

/-! Translate the saved register list by the difference of the two
stack-frame sizes. Check both runs of loads against their encodings. -/
namespace M0.Runtime.FrameAllocator.Return
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow
open Take (stack)
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

def wide : Saves := (Caller.callee.take 8).map Take.rebased
def short : Saves := (Caller.callee.drop 8).map Take.rebased

def ops : List Instruction :=
  Finish.loadsAt 4 entry wide ++ (Finish.loadsAt 2 (rv_next% entry [8]) short ++
    [⟨(rv_next% entry [13]),(rv_next% entry [14]),.core (.simple (.addi 2 2 576))⟩,
     ⟨(rv_next% entry [14]),(rv_next% entry [15]),.core (.jalr 0 1 0)⟩])

theorem decoded : sites.map Site.instruction = ops := by kernel_rfl

variable {r q : RegMap} {s : State} {xs : Saves}

theorem reload (sub : xs ⊆ Caller.callee) (saved : Take.Saved r s.mem)
    (sp : q.get 2 = stack) :
    ∀ c ∈ xs.map Take.rebased, Read imageBank s.mem (q.get 2 + c.2.signExtend 64) 8 (r.get c.1) := by
  intro c mem
  obtain ⟨k,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨legal,addr,_⟩ := Take.slotOK (sub hit)
  rw [sp]
  refine ⟨legal,?_⟩
  change Report.Word s.mem (physical (Take.slot k)) 8 _
  rw [addr]
  exact saved k (sub hit)

theorem run (h : Ready r s) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post r s t := by
  let a := Finish.restored r s.regs wide
  let b := Finish.restored r a short
  have base : b.get 2 + (576#12).signExtend 64 = r.get 2 := by
    change s.regs.get 2 + 576 = _
    rw [h.sp,h.stack]
    decide +kernel
  have first := reload (s := s) (q := s.regs) (List.take_subset 8 Caller.callee) h.saved h.sp
  have second := reload (s := s) (q := a) (List.drop_subset 8 Caller.callee) h.saved h.sp
  refine ⟨⟨b.set 2 (r.get 2),s.mem⟩,Instruction.link decoded ?_,rfl,?_,rfl⟩
  · unfold ops
    erw [Finish.popAt 4 (r := r) (by decide +kernel) first,
      Finish.popAt 2 (r := r) (by decide +kernel) second,PadIntegral.adjust (r.get 2) base,
      PadIntegral.jump (dest := exitPC) (by change jumpPc (r.get 1) = _; rw [h.ra]; decide +kernel)]
  intro k mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end M0.Runtime.FrameAllocator.Return
