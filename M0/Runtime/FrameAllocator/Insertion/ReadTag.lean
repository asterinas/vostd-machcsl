import M0.Runtime.FrameAllocator.Insertion.Inspect

namespace M0.Runtime.FrameAllocator.Insertion.Inspect
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Metadata.Borrow Allocation Iris
open PadIntegral (Read branch load)
open Report (Word)
open Probe (Keeps Different)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {s t : State} {lo base sp p id owner : PAddr} {k : Nat} {b : BootConfig} {c : Code}

def inspected (s : State) (a v owner : PAddr) := ((s.set 10 (Unused.cursor a)).set 11 v).set 12 owner

theorem checkRun (link : Linked p c) (a v : PAddr) (list : t.regs.get 8 = bucketVA base k)
    (data : Read imageBank t.mem (bucketVA base k + 24) 8 owner) :
    Early.run (p+160) ((t.set 10 (Unused.cursor a)).set 11 v)
      c.check imageBank = some (target p true owner,inspected t a v owner) := by
  have cond : bcond .BEQ owner 0 = decide (owner = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [bcond]
  apply Instruction.link link.check
  unfold checkOps State.set
  erw [load (op := .ld) (x := owner) data (by exact congrArg (·+24) list),
    branch _ link.id (by exact cond)]
  simp only [decide_eq_true_eq]
  rfl

theorem hit [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (link : Linked p c)
    (dyn : Claim.Dynamic cpu cfg K (Slot.va lo 7) (Slot.pa b lo 7))
    (ptr : t.regs.get 2 = sp)
    (ok : Resolve.Found t.mem (dst sp) lo)
    (list : t.regs.get 8 = bucketVA base k)
    (data : Read imageBank t.mem (bucketVA base k + 24) 8 owner)
    (tag : ∃ v, Word t.mem (Slot.pa b lo 7) 8 v ∧ v ≠ id)
    (keep : Keeps s t) (writes : Writes s.mem t.mem (physical (dst sp)) 16) :
    ∃ u, Binary.path phys K cpu cfg (p+156) (t.own cpu) (inspectRows p c) (target p true owner)
      (u.own cpu) ∧ Checked s u base sp k id owner true := by
  obtain ⟨v,word,diff⟩ := tag
  have start := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (pointerRun link (t := t) ptr ok)
  have read := Enlist.load cpu hc access (s := t.set 10 (Unused.cursor lo)) dyn
    (p+158) c.tag 10 11 56 v rfl word link.tag (by decide) link.loc
  rw [link.npc] at read
  have test := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (checkRun link (t := t) lo v list data)
  refine ⟨_,(start.append read).append test,?_,writes,fun _ => ⟨list,diff,rfl⟩⟩
  intro i hi
  have old := keep i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact old

end M0.Runtime.FrameAllocator.Insertion.Inspect
