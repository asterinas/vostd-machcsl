import M0.Runtime.Kspace.Table.AllocEntry.Claimed.Metadata
import M0.Runtime.Kspace.Table.AllocEntry.Claimed.Stack
import M0.Runtime.Kspace.Table.AllocEntry.Prologue
import M0.Runtime.Kspace.Table.Claim.Link

/-! The success tag skips the panic call. The body passes the new
level, a3 = 0 and its stack result buffer to the linked shared-claim
routine. Neither the parent level nor the child address is constant. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Claimed
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (core literal branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t : State} {d : Nat} {a : PAddr} {l : BitVec 8}

def called (s : State) (d : Nat) (l : BitVec 8) :=
  let v := (s.set 12 1).set 21 (l.setWidth 64 + (-1))
  let v := (v.set 12 ((l-1).setWidth 64)).set 12 (metadata l)
  let v := (v.set 10 (dest d)).set 13 0
  (v.set 1 (PcRel.upper (rv_pc% KA.tableAllocEntry [37]) KA.tableClaim)).set 1 claimReturn

theorem prepare (h : Input b s a d l) :
    Early.run allocReturn s claim imageBank = some (Table.Claim.entry,called s d l) := by
  have cmp : bcond .BNE (s.regs.get 10) 1 = false := by rw [h.tag]; rfl
  apply Instruction.link (ops := rv_ops% claim) (by kernel_rfl)
  erw [literal 1,branch (dest := past) false (by decide +kernel) (by exact cmp) (by kernel_rfl),
    Steps.addi (l.setWidth 64 + (-1)) (by exact congrArg (· + (-1)) h.level),
    Pool.Transfer.Caller.andi ((l-1).setWidth 64) (by exact decrement l),
    Segment.shl (metadata l), Steps.addi (dest d) (by exact congrArg (· + 8) h.stack),
    literal 0,core 1 (PcRel.upper (rv_pc% KA.tableAllocEntry [37]) KA.tableClaim)]
  kernel_rfl

theorem ready (h : Input b s a d l) : Table.Claim.Ready b (called s d l) a (dest d) :=
  ⟨h.page,rfl,rfl,h.frame,h.pub,h.free,(stackOK h.room).output h.space,(stackOK h.room).low⟩

theorem post (h : Input b s a d l) (after : Table.Claim.Post b (called s d l) t a (dest d)) :
    Post b s t a d l := by
  have stack : t.regs.get 2 = Stack.addr d := (after.regs 2 (by decide)).trans h.stack
  have val := after.result.2
  have pointer : Unused.cursor a = Slot.va a 0 := (BitVec.add_zero _).symm
  have pos : dest d + 8 = Stack.addr d + 16 := by rw [dest,BitVec.add_assoc]; rfl
  rw [pointer,pos] at val
  have dataEq : Table.Claim.first (called s d l) = data l := dataStore l
  have flagsEq : Table.Claim.last (called s d l) = 0 := flagsStore l
  refine ⟨⟨stack,after.result.1,val⟩,dataEq ▸ after.published.data,flagsEq ▸ after.published.flags,
    after.published.lock,after.published.table,after.published.count,after.published.unlinked,
    ?_,after.writes⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨h1,h10,h11,h12,h13,h14,h15,h16,h17,h21⟩ := hk
  rw [after.regs k (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨h11,h12,h14,h15,h16,h17⟩)]
  simp only [called,State.set,RegMap.get,RegMap.set,ite_eq_right h1,ite_eq_right h10,
    ite_eq_right h12,ite_eq_right h13,ite_eq_right h21]

end M0.Runtime.Kspace.Table.AllocEntry.Claimed
