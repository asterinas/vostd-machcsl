import M0.Runtime.Kspace.Record.Code
import M0.Runtime.FrameAllocator.Take.Spec

/-! The kernel table builder reuses the upper end of the caller frame.
Five of its eleven saved registers lie above the ordinary stack span.
Keep the actual link register and the existence of the remaining words.
The lower six slots are covered by StackSpace. -/
namespace M0.Runtime.Kspace.Record
open MachCSL M0.Early Allocation Metadata FrameAllocator
open Report (Word)

structure Upper (m : Memory) : Prop where
  ra : Word m (Caller.addr (1,344)) 8 returnPC
  fp : Has m (Caller.addr (8,336)) 8
  s1 : Has m (Caller.addr (9,328)) 8
  s2 : Has m (Caller.addr (18,320)) 8
  s3 : Has m (Caller.addr (19,312)) 8

theorem Upper.ofSaved {m : Memory} {r : RegMap} (h : Take.Saved (r.set 1 returnPC) m) :
    Upper m :=
  ⟨h (1,344) (by decide),⟨_,h (8,336) (by decide)⟩,⟨_,h (9,328) (by decide)⟩,
    ⟨_,h (18,320) (by decide)⟩,⟨_,h (19,312) (by decide)⟩⟩

end M0.Runtime.Kspace.Record
