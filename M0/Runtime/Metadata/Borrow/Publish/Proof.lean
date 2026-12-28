import M0.Runtime.Metadata.Borrow.Publish.Spec
import M0.Runtime.PadIntegral.Steps

/-! Both SDs execute while the lock remains held. The first sets the tag,
the second fills the adjacent payload. No previous payload value is needed. -/
namespace M0.Runtime.Metadata.Borrow.Publish
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open M0.Early.Instruction (execute)

set_option maxRecDepth 32768
set_option maxHeartbeats 600000

def ops : List Instruction :=
  let p := Root.returnPC
  [⟨p,p+2,.core (.simple (.addi 10 0 1))⟩,
   ⟨p+2,p+6,.store .sd 18 10 16⟩,
   ⟨p+6,p+10,.store .sd 18 9 24⟩]

theorem decoded : sites.map Site.instruction = ops := by kernel_rfl

variable {l : Layout} {s : State} {pa : PAddr}

private theorem first (h : Ready s pa l) : Has s.mem l.tagPA 8 := ⟨0,h.empty⟩

private theorem second (h : Ready s pa l) : Has (put l.tagPA 8 1 s.mem) (l.tagPA+8) 8 :=
  h.slot.put _ _ _

private theorem executeAll (h : Ready s pa l) :
    execute imageBank Root.returnPC s ops =
      some (exitPC,⟨s.regs.set 10 1,installed l s.mem pa⟩) := by
  have tag : (s.regs.set 10 1).get 18 + BitVec.signExtend 64 16#12 = l.base+16 := by
    change s.regs.get 18 + 16 = _
    rw [h.table]
  have slot : (s.regs.set 10 1).get 18 + BitVec.signExtend 64 24#12 = l.base+24 := by
    change s.regs.get 18 + 24 = _
    rw [h.table]
  have value : Store.sd.value ((s.regs.set 10 1).get 9) = pa := h.root
  unfold ops
  erw [PadIntegral.literal 1,execute,ite_eq_left rfl,
    Allocation.store (op := .sd) tag rfl l.first (first h),Option.bind_some,
    execute,ite_eq_left rfl,Allocation.store (op := .sd) slot l.adjacent l.second (second h),
    Option.bind_some,value]
  rfl

private theorem footprint (l : Layout) (m : Memory) (pa : PAddr) :
    Writes m (installed l m pa) l.tagPA 16 := by
  have eq : (l.tagPA+8).toNat = l.tagPA.toNat + 8 := l.nowrap
  exact ((Writes.store m l.tagPA 8 1).widen (Nat.le_refl _) (by omega)).trans
    ((Writes.store _ (l.tagPA+8) 8 pa).widen (by omega) (by omega))

theorem run (h : Ready s pa l) :
    ∃ t, Early.run Root.returnPC s sites imageBank = some (exitPC,t) ∧ Post s t pa l := by
  have w := footprint l s.mem pa
  have sep : apart (l.tagPA+8) 8 l.tagPA 8 := Or.inr (Nat.le_of_eq l.nowrap.symm)
  exact ⟨_,Instruction.link decoded (executeAll h),rfl,rfl,w.keep h.held l.sep,
    other (same (first h) _) sep _,same (second h) _,w⟩

end M0.Runtime.Metadata.Borrow.Publish
