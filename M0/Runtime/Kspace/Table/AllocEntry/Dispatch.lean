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

def forwarded (img : Image) (s : State) :=
  let t := (s.set 19 (s.regs.get 11)).set 18 (s.regs.get 12)
  let t := (t.set 10 (PcRel.upper dispatchPC KA.frameAllocatorRef)).set 10 KA.frameAllocatorRef
  let t := ((t.set 11 (tablePtr img)).set 10 (dataPtr img)).set 13 Next.allocator
  ((t.set 11 4096).set 12 4096).set 1 allocReturn

def called (img : Image) (s : State) (d : Nat) (root : PAddr) (l : BitVec 8) (value : PAddr) :=
  forwarded img (tested s d root l value)

/-- The vtable dispatch works for any live caller, independently of
where its parent descriptor and entry argument are stored. -/
theorem dispatchRun (ro : ReadOnly img s.mem) (data : Next.ImageOK img) :
    Early.run allocatePC s allocate imageBank = some (Next.allocator,forwarded img s) := by
  have obj : Read imageBank s.mem KA.frameAllocatorRef 8 (dataPtr img) :=
    ⟨by decide +kernel,ro data.object⟩
  have vt : Read imageBank s.mem (KA.frameAllocatorRef+8) 8 (tablePtr img) :=
    ⟨by decide +kernel,ro data.vtable⟩
  have slot : Read imageBank s.mem (tablePtr img+24) 8 Next.allocator :=
    ⟨data.legal,data.slot.word ro⟩
  apply Instruction.link (ops := rv_ops% allocate) (by kernel_rfl)
  erw [move (s.regs.get 11),move (s.regs.get 12),
    core 10 (PcRel.upper dispatchPC KA.frameAllocatorRef),core 10 KA.frameAllocatorRef,
    load (op := .ld) vt (by kernel_rfl),load (op := .ld) obj (by kernel_rfl),
    load (op := .ld) slot (by kernel_rfl),core 11 4096,core 12 4096]
  kernel_rfl

theorem testRun {argPtr refPtr : PAddr}
    (h : Indirect b s root d argPtr refPtr value l) (inner : l ≠ 1) (empty : value &&& 1 = 0) :
    Early.run checkPC ((loaded s d root argPtr refPtr).set 21 (l.setWidth 64))
      (check ++ present) imageBank =
      some (allocatePC,tested s d root l value argPtr refPtr) := by
  have test := checkRun (loaded s d root argPtr refPtr) l
  have valid := presentRun h
  rw [decide_eq_false inner] at test
  rw [ite_eq_left empty] at valid
  exact run_chain test valid

theorem post (img : Image) (h : Ready b s root d idx value l) :
    Called s (called img s d root l value) d l := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,h.room.saved h.space,h.room.writes s⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> rfl

end M0.Runtime.Kspace.Table.AllocEntry
