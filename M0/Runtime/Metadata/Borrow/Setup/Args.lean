import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Setup.Init

/-! Two further closure fields supply the pointer to the allocation and
the pointer to the start of tracked memory. The saved root address uses
the linear mapping, irrespective of the physical page number. -/
namespace M0.Runtime.Metadata.Borrow.Setup
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)
open PadIntegral (Read core)
open Capture (setupPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

def argOps : List Instruction :=
  let p := setupPC
  [⟨p+36,p+38,.load .ld 11 8 8⟩,
   ⟨p+38,p+40,.store .sd 2 11 72⟩,
   ⟨p+40,p+42,.load .ld 11 8 16⟩,
   ⟨p+42,p+44,.store .sd 2 11 64⟩,
   ⟨p+44,p+46,.core (.simple (.add 9 9 23))⟩,
   ⟨p+46,p+48,.store .sd 2 9 56⟩]

def loaded (r : RegMap) (base start : PAddr) :=
  (((initialized r).set 11 base).set 11 start).set 9 (r.get 9 + direct)

variable {s : State} {base start : PAddr}

private theorem baseAfter (h : Ready s base start) :
    Read imageBank (install s.mem (first s.regs)) (s.regs.get 8+8) 8 base := by
  refine ⟨h.basePtr.1,preserve _ h.basePtr.2 ?_⟩
  intro item hi
  have mem : item.1 ∈ locations (s.regs.get 2) := by
    exact List.mem_append_left ((remaining s.regs base start).map Prod.fst)
      (List.mem_map_of_mem (f := Prod.fst) hi)
  exact (List.pairwise_cons.mp h.distinct).1 _ (List.mem_cons_of_mem _ mem)

private theorem startAfter (h : Ready s base start) :
    Read imageBank (put (physical (s.regs.get 2 + 72)) 8 base (install s.mem (first s.regs)))
      (s.regs.get 8+16) 8 start := by
  have apart := (List.pairwise_cons.mp (List.pairwise_cons.mp h.distinct).2).1
  refine ⟨h.startPtr.1,other (preserve _ h.startPtr.2 ?_) (apart _ ?_) _⟩
  · intro item hi
    exact apart _ (List.mem_append_left ((remaining s.regs base start).map Prod.fst)
      (List.mem_map_of_mem (f := Prod.fst) hi))
  simp [locations]

theorem args (h : Ready s base start) (rest : List Instruction) :
    execute imageBank (rv_next% setupPC [14]) ⟨initialized s.regs,install s.mem (first s.regs)⟩
      (argOps ++ rest) =
    execute imageBank (rv_next% setupPC [20]) ⟨loaded s.regs base start,
      install (install s.mem (first s.regs)) ((remaining s.regs base start).take 3)⟩ rest := by
  have used := (CanStore.split (us := first s.regs) h.slots).2
  unfold remaining at used
  simp only [argOps,List.cons_append,List.nil_append]
  erw [PadIntegral.load (op := .ld) (x := base) (baseAfter h),Segment.save used,
    PadIntegral.load (op := .ld) (x := start) (startAfter h),Segment.save used.tail,
    core 9 (s.regs.get 9 + direct) (by simp only [Action.compute,computeSimple,applyWord_eq]; rfl),
    Segment.save used.tail.tail]
  rfl

end M0.Runtime.Metadata.Borrow.Setup
