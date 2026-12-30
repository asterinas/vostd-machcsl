import M0.Runtime.FrameAllocator.Insertion.ReadTag
import M0.Runtime.FrameAllocator.Insertion.Issue

/-! Compare the buddy tag with an existing or newly reserved ID.
The equal-tag path enters the merge code outside this contract. -/
namespace M0.Runtime.FrameAllocator.Insertion.Inspect
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Metadata.Borrow Allocation
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {p base id : PAddr} {k : Nat} {xs : List Site} {s t u : State}

def compareOps (p : PAddr) : List Instruction :=
  [⟨p+164,p+168,.core (.simple (.branch .BEQ 11 12 34))⟩,
   ⟨p+168,p+170,.jump 0 120⟩]

def storeOps (p : PAddr) : List Instruction :=
  [⟨p+192,p+194,.store .sd 8 12 24⟩,
   ⟨p+194,p+198,.core (.simple (.branch .BNE 11 12 94))⟩]

def installed (s : State) (base : PAddr) (k : Nat) (id : PAddr) : State :=
  ⟨s.regs,put (field base k 24) 8 id s.mem⟩

theorem compareRun (linked : xs.map Site.instruction = compareOps p)
    (merge : (p+198).toNat % 2 = 0) (exit : (p+288).toNat % 2 = 0)
    (tag : t.regs.get 11 ≠ id) (label : t.regs.get 12 = id) :
    Early.run (p+164) t xs imageBank = some (p+288,t) := by
  have skip : bcond .BEQ (t.regs.get 11) (t.regs.get 12) = false := by
    rw [label]; exact beq_eq_false_iff_ne.mpr tag
  apply Instruction.link linked
  unfold compareOps
  erw [PadIntegral.branch false merge (by exact skip),
    Steps.jump (p+288) (by rw [ite_eq_right (by decide),BitVec.add_assoc]; rfl) exit]
  rfl

theorem storeRun (linked : xs.map Site.instruction = storeOps p)
    (exit : (p+288).toNat % 2 = 0)
    (legalAt : legal (bucketVA base k + 24) 8 imageBank = true)
    (slot : Has t.mem (field base k 24) 8)
    (ptr : t.regs.get 8 = bucketVA base k) (tag : t.regs.get 11 ≠ id)
    (inc : ListId.Post t u id) :
    Early.run (p+192) u xs imageBank = some (p+288,installed u base k id) := by
  have list : u.regs.get 8 = bucketVA base k := (inc.keeps 8).trans ptr
  have skip : bcond .BNE (u.regs.get 11) (u.regs.get 12) = true := by
    rw [inc.keeps 11,inc.old]
    exact bne_iff_ne.mpr tag
  apply Instruction.link linked
  unfold storeOps
  erw [Segment.store (op := .sd) legalAt (inc.writes.has slot) id (congrArg (·+24) list) inc.old,
    PadIntegral.branch true exit (by exact skip)]
  rfl

theorem post (slot : Has t.mem (field base k 24) 8)
    (sep : apart (field base k 24) 8 ListId.counter 8)
    (keeps : Probe.Keeps s t) (inc : ListId.Post t u id) :
    Probe.Keeps s (installed u base k id) ∧
    Word (installed u base k id).mem (field base k 24) 8 id ∧
    Word (installed u base k id).mem ListId.counter 8 (id+1) := by
  refine ⟨?_,same (inc.writes.has slot) id,other inc.count sep id⟩
  intro i hi
  have old := keeps i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact (inc.keeps _ (by decide)).trans old

end M0.Runtime.FrameAllocator.Insertion.Inspect
