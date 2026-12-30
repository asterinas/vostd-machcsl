import M0.Layout.PcRel
import M0.Runtime.FrameAllocator.Insertion.ActivatePath

/-! The global insertion uses the same LR/SC and descriptor stores
as a local insertion. Its stronger initial cells imply Released. -/
namespace M0.Runtime.FrameAllocator.Enlist
open MachCSL M0.Early Metadata Metadata.Borrow Allocation

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

def globalCode : Insertion.Activate.Code where
  loop := loop
  prep := prepare
  first := first
  second := second
  order := order
  vtable := vtable
  flag := flag
  publish := publish
  selectList := selectList
  upper := PcRel.upper (rv_next% preparePC [1]) table

theorem linked : Insertion.Activate.Linked entry globalCode := by
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro s; kernel_rfl
  · exact {}
  · exact {}
  · exact {}
  · exact {}
  · intro s; kernel_rfl
  · exact {}
  intro s
  apply Instruction.link (ops := rv_ops% selectList) (by kernel_rfl)
  erw [PadIntegral.move (s.regs.get 27)]
  rfl

def write := Insertion.Activate.write
def done := Insertion.Activate.done globalCode.upper

variable {b : BootConfig} {s : State} {lo : PAddr} {k : Nat}

theorem inputs (h : Ready b s lo k) : Insertion.Activate.Ready b s lo k :=
  ⟨h.frame,.ofCell h.cell,h.cursor,h.addr,h.unused,h.order⟩

theorem apartSlots (p : Plan b) (frame : Slot.Frame b lo) (i j : Nat)
    (hi : i < 8 := by decide) (hj : j < 8 := by decide) (ne : i ≠ j := by decide) :
    apart (Slot.pa b lo i) 8 (Slot.pa b lo j) 8 :=
  Insertion.Activate.apartSlots p frame i j hi hj ne

theorem post (p : Plan b) (h : Ready b s lo k) : Post b s (done b s lo k) lo k :=
  Insertion.Activate.post globalCode.upper p (inputs h)

end M0.Runtime.FrameAllocator.Enlist
