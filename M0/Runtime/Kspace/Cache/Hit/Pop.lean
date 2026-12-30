import M0.Runtime.Kspace.Cache.Borrow
import M0.Runtime.Kspace.Cache.Hit.Spec

/-! The bounds check tests the old count against thirteen. The address
uses that same count because the borrow flag occupies the first word.
The decremented count is published after the payload has been read. -/
namespace M0.Runtime.Kspace.Cache.Hit
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (Read core load branch)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def address (i : Fin 12) := KA.frameCache + BitVec.ofNat 64 (8*(i.val+1))

theorem slots : ∀ i : Fin 12, Outside (page i.val) 8 := by
  unfold Outside
  decide +kernel

private theorem bounds : ∀ i : Fin 12,
    bcond .BEQ (length i) 0 = false ∧ bcond .BGEU (length i) 13 = false ∧
    length i + (-1) = remaining i ∧ (length i <<< 3) + Next.cacheSlot = address i ∧
    Early.legal (address i) 8 imageBank = true := by decide +kernel

def selected (r : RegMap) (i : Fin 12) (a : PAddr) :=
  let q := (((Cache.Borrow.acquired r).set 11 (length i)).set 12 13).set 10 (remaining i)
  ((q.set 11 (length i <<< 3)).set 11 (address i)).set 11 a

def claimed (m : Memory) := put Enter.borrowPA 8 (-1) m
def popped (m : Memory) (i : Fin 12) := put Enter.countPA 8 (remaining i) (claimed m)
def result (s : State) (i : Fin 12) (a : PAddr) : State :=
  ⟨Cache.Borrow.released (selected s.regs i a),put Enter.borrowPA 8 0 (popped s.mem i)⟩

variable {r : RegMap} {s : State} {a old : PAddr} {i : Fin 12}

theorem select (h : Ready r s i a old) :
    Early.run Enter.countPC ⟨Cache.Borrow.acquired s.regs,claimed s.mem⟩ (Enter.count ++ take) imageBank =
      some (Batch.hitPC,⟨selected s.regs i a,popped s.mem i⟩) := by
  obtain ⟨nz,small,sub,addr,legal⟩ := bounds i
  have count : Read imageBank (claimed s.mem) Enter.countVA 8 (length i) :=
    ⟨by decide +kernel,other h.count Enter.separate _⟩
  have head : Read imageBank (claimed s.mem) (address i) 8 a :=
    ⟨legal,other h.head (slots i).1 _⟩
  have offset : s.regs.get 18 + 104 = Enter.countVA := by rw [h.cache]; kernel_rfl
  apply Instruction.link (ops := (rv_ops% Enter.count) ++ (rv_ops% take)) (by kernel_rfl)
  simp only [List.cons_append,List.nil_append]
  erw [load (op := .ld) count (by exact offset),
    branch (dest := Enter.refillPC) false (by decide +kernel) (by exact nz) (by kernel_rfl),
    core 12 13,Steps.addi (remaining i) (by exact sub),
    branch (dest := boundsPC) false (by decide +kernel) (by exact small) (by kernel_rfl),
    Segment.shl (length i <<< 3),Segment.add (address i) (by
      change (length i <<< 3) + s.regs.get 18 = address i
      rw [h.cache,addr]),
    Segment.deref head,Segment.store (op := .sd) count.1 ⟨_,count.2⟩ (remaining i) (by exact offset),
    Steps.jump Batch.hitPC]
  rfl

theorem held (h : Ready r s i a old) : Word (popped s.mem i) Enter.borrowPA 8 (-1) :=
  other (same ⟨_,h.free⟩ (-1)) (by decide +kernel) _

theorem execute (h : Ready r s i a old) :
    Early.run entry s sites imageBank = some (Debit.entry,result s i a) := by
  have reg : (selected s.regs i a).get 18 = Next.cacheSlot := h.cache
  have endStep := Cache.Borrow.release reg (m := popped s.mem i) ⟨by decide +kernel,held h⟩
  have path := run_chain (run_chain (Cache.Borrow.acquire h.cache h.size h.free) (select h)) endStep
  rw [sites,claim,List.append_assoc Enter.borrow]
  exact path

end M0.Runtime.Kspace.Cache.Hit
