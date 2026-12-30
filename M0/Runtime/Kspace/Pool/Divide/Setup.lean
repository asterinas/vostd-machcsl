import M0.Code.Project
import M0.Layout.PcRel
import M0.Runtime.Kspace.Pool.Divide.Prepare
import M0.Runtime.Metadata.Steps

/-! Save the set pointer and initialize the fixed registers once.
Subsequent iterations descend through the list headers in place. -/
namespace M0.Runtime.Kspace.Pool.Divide
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Split (Registers Layout Interior right distribute dst spill Keeps)
open Detach (Target)
open PadIntegral (core literal)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {base : PAddr} {cap : Nat} {b : BootConfig} {s : State} {a sp : PAddr} {req k : Nat} {model : Model}

variable (src : Target)

def prepared (base : PAddr) (s : State) (a sp : PAddr) (k : Nat) : State :=
  let r := ((s.regs.set 10 (Insertion.bucketVA base k)).set 19 a).set 22 (Insertion.bucketVA base k + (-32))
  let r := ((r.set 10 (PcRel.upper (tablePCRel src) Enlist.table)).set 23 4096).set 24 Enlist.table
  let r := (r.set 25 (-2)).set 26 ListId.address
  ⟨r.set 8 ListId.bound,put (spill sp) 8 base s.mem⟩

theorem setupRun (h : Ready b s a sp req k model base cap) :
    Early.run (entry src) s (setup src) imageBank = some (loopPC src,prepared src base s a sp k) := by
  have sum : s.regs.get 10 + s.regs.get 17 = Insertion.bucketVA base k := by rw [h.set,h.offset]; rfl
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Split.setup) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.setup) (by kernel_rfl)
  all_goals erw [Segment.store (op := .sd) h.layout.save (h.layout.place h.space (sp+8))
      base (congrArg (· + 8) h.spAt) h.set,
    Segment.add (Insertion.bucketVA base k) (by exact sum),Segment.add a (by exact h.address),
    Steps.addi (Insertion.bucketVA base k + (-32))]
  case' shared =>
    erw [core 10 (PcRel.upper (tablePCRel .shared) Enlist.table),core 23 4096,
      Steps.addi Enlist.table (by kernel_rfl),literal (-2),core 26 (listPCRel .shared + 0x36000),
      Steps.addi ListId.address (by
        change listPCRel .shared + 0x36000 + (0x22c#12).signExtend 64 = ListId.address
        decide +kernel)]
  case' hart =>
    erw [core 10 (PcRel.upper (tablePCRel .hart) Enlist.table),core 23 4096,
      Steps.addi Enlist.table (by kernel_rfl),literal (-2),core 26 (listPCRel .hart + 0x37000),
      Steps.addi ListId.address (by
        change listPCRel .hart + 0x37000 + (0x82c#12).signExtend 64 = ListId.address
        decide +kernel)]
  all_goals erw [literal (-3),Segment.shr ListId.bound
    (by change ((-3 : PAddr) >>> 1) = ListId.bound; decide +kernel)]
  case' shared => erw [Steps.jump (loopPC .shared)]
  case' hart => erw [Steps.jump (loopPC .hart)]
  all_goals erw [RegMap.set_set_same,RegMap.set_set_same]
  all_goals rfl

theorem setupPost (p : Plan b) (h : Ready b s a sp req k model base cap) :
    Loop b (prepared src base s a sp k) a sp req k model base cap ∧ Keeps s (prepared src base s a sp k) ∧
    Effect b a sp req k s.mem (prepared src base s a sp k).mem base := by
  have write := Writes.store s.mem (spill sp) 8 base
  have low := h.layout.below
  refine ⟨⟨⟨⟨h.spAt,h.requested,h.current,h.cursor,h.unused⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      h.toData.stack p write (by omega),h.layout,same (h.layout.place h.space (sp+8)) base⟩,
    ?_,write.toShape,?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    obtain ⟨_,e8,e10,_,_,_,_,_,_,e19,e22,e23,e24,e25,e26,_⟩ := hi
    simp only [prepared,RegMap.get,RegMap.set,ite_eq_right e8,ite_eq_right e10,
      ite_eq_right e19,ite_eq_right e22,ite_eq_right e23,ite_eq_right e24,
      ite_eq_right e25,ite_eq_right e26]
  intro q len x old sep _ _ _ _
  exact write.keep old (by unfold apart at sep ⊢; omega)

end M0.Runtime.Kspace.Pool.Divide
