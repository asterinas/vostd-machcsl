import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Retry.Proof

/-! Recover the second call's register and slot contract. Keep arithmetic
in the same order as the two 96-byte stack adjustments and split iterator
until the final register equalities, to avoid unfolding the entire run. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
local instance retryResultWindow : Stack.Window := .whole

open private M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot.Input.pointerSize
  from M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Link

namespace Input
variable (x : Input)

theorem retryEntryRaw :
    let s := x.retryLast
    let a := Success.initrd
    s.regs.get 2 = .lit ((((sp a + -96)+96)+ -96)+96) ∧ s.regs.get 8 = .lit a.out ∧
      s.regs.get 9 = .lit a.cursor ∧ s.regs.get 18 = .lit KA.deviceTree ∧
      s.regs.get 22 = .lit (1 + (a.key.path-1)) ∧ s.regs.get 24 = .lit ((a.key.width+1)-1) ∧
      s.regs.get 26 = .lit x.body ∧ s.regs.get 13 = .lit 4 ∧
      s.regs.get 23 = .lit x.total ∧ s.regs.get 25 = .lit x.used := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals kernel_rfl

theorem retryEntrySlots :
    let s := x.retryLast
    let a := Success.initrd
    SkipReturn.Slot s.cells (a.cursor+0) (.ptr x.pos) ∧
      SkipReturn.Slot s.cells (a.cursor+8) (.lit x.body) ∧
      SkipReturn.Slot s.cells (sp a+8) (.ptr x.pos) := by
  dsimp only
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals kernel_rfl

variable {x}

theorem Valid.retryLive (h : x.Valid) :
    Padding.Entry x.retryLast Success.initrd (x.j+8) x.limit x.total x.used := by
  obtain ⟨a,b,c,d,e,f,g,w,total,n⟩ := x.retryEntryRaw
  obtain ⟨ptr,left,save⟩ := x.retryEntrySlots
  have spOk : (((sp Success.initrd + -96)+96)+ -96)+96 = sp Success.initrd := by kernel_rfl
  have keyOk : 1 + (Success.initrd.key.path-1) = Success.initrd.key.path := by kernel_rfl
  have widthOk : Success.initrd.key.width+1-1 = Success.initrd.key.width := by kernel_rfl
  have pos : x.pos = addr (x.j+8) := by
    unfold Input.pos
    exact (congrArg (fun p : PAddr => p+8) (BitVec.zero_add (addr x.j))).trans (BitVec.ofNat_add x.j 8).symm
  refine ⟨⟨a.trans (congrArg Value.lit spOk),b,c,d,
      e.trans (congrArg Value.lit keyOk),f.trans (congrArg Value.lit widthOk),
      g.trans (congrArg Value.lit h.body),?_,?_⟩,?_,w,total,n,
    M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot.Input.pointerSize h⟩
  · exact (congrArg (fun j => SkipReturn.Slot x.retryLast.cells (Success.initrd.cursor+0) (.ptr j)) pos).mp ptr
  · exact (congrArg (fun j => SkipReturn.Slot x.retryLast.cells (Success.initrd.cursor+8) (.lit j)) h.body).mp left
  · exact (congrArg (fun j => SkipReturn.Slot x.retryLast.cells (sp Success.initrd+8) (.ptr j)) pos).mp save

end Input

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
