import M0.Runtime.Metadata.Borrow.Follow.Proof
import M0.Runtime.Metadata.Borrow.Descend.Link
import M0.Runtime.Metadata.Borrow.Captured.Live
import M0.Runtime.Metadata.Borrow.Segment.Pointer

/-! Recover the live state on a hit without allocating or updating
anything. The loaded child can itself be an installed pointer or zero. -/
namespace M0.Runtime.Metadata.Borrow.Follow
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Reserve (Level)
open Descend (offset cursor address destReg shift)
open Pools Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1100000

variable {s t : State} {b : BootConfig} {bank : RamBank} {a i pte : PAddr}
    {c : Cursors} {l : Level}

theorem ready (p : Plan b) (page : Page b a) (l : Level)
    (h : Captured.Live b c s i) (input : s.regs.get 10 = Encode.encoded a 0) :
    Ready b.ram s a l := by
  obtain ⟨ok,phys⟩ := Descend.table p page (s.regs.get 18) l
  refine ⟨by rw [input,Segment.nonleaf page],by rw [input,BitVec.and_comm,Captured.decode page],
    h.linear,h.indexMask,?_,phys,ok,?_⟩
  · rw [h.sp]
    exact ⟨legal_of_within p.image h.ppnMask.1,h.ppnMask.2⟩
  rw [h.sp,Descend.word]
  apply Or.inr
  have hi := Nat.le_of_lt (Captured.slotBound (s.regs.get 18) (shift l))
  rw [page.dstWord hi]
  have lower := page.low
  rw [p.table_eq] at lower
  exact Nat.le_trans (by decide +kernel) (Nat.le_trans lower (Nat.le_add_right _ _))

theorem postAccess (p : Plan b) (page : Page b a) (post : Post s t a l pte) :
    legal (t.regs.get (destReg l)) 8 b.ram = true ∧
      physical (t.regs.get (destReg l)) = address a (s.regs.get 18) l := by
  rw [post.slot]
  exact Descend.table p page _ _

theorem live (h : Captured.Live b c s i) (post : Post s t a l pte) : Captured.Live b c t i := by
  refine ⟨⟨by rw [post.mem]; exact h.toSlots,by rw [post.mem]; exact h.fields,
    by rw [post.mem]; exact h.untracked,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals try unfold bootGP
  all_goals rw [post.keeps _ (by decide)]
  exact h.sp
  exact h.info
  exact h.index
  exact h.allocator
  exact h.window
  exact h.linear
  exact h.one
  exact h.indexMask
  exact h.gp
  exact h.target
  exact h.delta
  exact h.base

theorem hit (l : Level) (page : Page b a) : dest l (Encode.encoded a 0) = present l := by
  rw [dest,Segment.validPointer page]
  rfl

theorem miss (l : Level) : dest l 0 = Descend.exitPC l := by rfl

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (covered : bank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready bank s a l) (pte : PAddr) :
    (contract (GF := GF) cpu s a l pte).Valid phys K cpu cfg :=
  Segment.Cell.valid cpu hc covered access (run h pte)

end M0.Runtime.Metadata.Borrow.Follow
