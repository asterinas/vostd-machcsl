import M0.Runtime.Kspace.Table.AllocEntry.Prologue
import M0.Layout.PcRel

/-! The PageTableEntry routine and the root constructor dispatch to
the same vtable slot. Neither its data pointer nor its vtable address
is hard-coded in this contract. -/
namespace M0.Runtime.Kspace.Table.AllocEntry
open MachCSL LeanRV64D M0.Early M0.Bare Allocation Metadata Metadata.Borrow
open FrameAllocator.Feed (dataPtr tablePtr)
open PadIntegral (Read core load move)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s : State} {root value : PAddr} {d idx : Nat} {l : BitVec 8}
    {img : Image}

def called (img : Image) (s : State) (d : Nat) (root : PAddr) (l : BitVec 8) (value : PAddr) :=
  let t := tested s d root l value
  let t := (t.set 19 (s.regs.get 11)).set 18 (s.regs.get 12)
  let t := (t.set 10 (PcRel.upper dispatchPC KA.frameAllocatorRef)).set 10 KA.frameAllocatorRef
  let t := ((t.set 11 (tablePtr img)).set 10 (dataPtr img)).set 13 Next.allocator
  ((t.set 11 4096).set 12 4096).set 1 allocReturn

theorem dispatchRun (h : Ready b s root d idx value l) (a : Allocate img s value l) :
    Early.run allocatePC (tested s d root l value) allocate imageBank =
      some (Next.allocator,called img s d root l value) := by
  have ro : ReadOnly img (install s.mem (spills d s.regs)) :=
    Next.keepReadOnly (h.room.writes s) a.ro h.room.below
  have obj : Read imageBank (install s.mem (spills d s.regs)) KA.frameAllocatorRef 8 (dataPtr img) :=
    ⟨by decide +kernel,ro a.data.object⟩
  have vt : Read imageBank (install s.mem (spills d s.regs)) (KA.frameAllocatorRef+8) 8 (tablePtr img) :=
    ⟨by decide +kernel,ro a.data.vtable⟩
  have slot : Read imageBank (install s.mem (spills d s.regs)) (tablePtr img+24) 8 Next.allocator :=
    ⟨a.data.legal,a.data.slot.word ro⟩
  apply Instruction.link (ops := rv_ops% allocate) (by kernel_rfl)
  unfold tested
  erw [move (s.regs.get 11),move (s.regs.get 12),
    core 10 (PcRel.upper dispatchPC KA.frameAllocatorRef),core 10 KA.frameAllocatorRef,
    load (op := .ld) vt (by kernel_rfl),load (op := .ld) obj (by kernel_rfl),
    load (op := .ld) slot (by kernel_rfl),core 11 4096,core 12 4096]
  kernel_rfl

theorem allocateRun (h : Ready b s root d idx value l) (a : Allocate img s value l) :
    Early.run checkPC ((loaded s d root).set 21 (l.setWidth 64))
      (check ++ present ++ allocate) imageBank =
      some (Next.allocator,called img s d root l value) := by
  have test := checkRun (loaded s d root) l
  have valid := presentRun h
  rw [decide_eq_false a.inner] at test
  rw [ite_eq_left a.empty] at valid
  exact run_chain (run_chain test valid) (dispatchRun h a)

theorem post (img : Image) (h : Ready b s root d idx value l) :
    Called s (called img s d root l value) d l := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,h.room.saved h.space,h.room.writes s⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> rfl

end M0.Runtime.Kspace.Table.AllocEntry
