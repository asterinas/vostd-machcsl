import M0.Runtime.Kspace.Table.Claim.Bounds
import M0.Runtime.Kspace.Table.Claim.Memory

/-! Between the compare-exchange and return, this routine only
computes a vtable address, extracts the high metadata halfword, and
selects the release fence for the shared-reference case. -/
namespace M0.Runtime.Kspace.Table.Claim
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (core literal branch jump)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t u v : State} {a dst ra : PAddr} {b : BootConfig} {m n : Memory}

def taken (b : BootConfig) (s : State) (a : PAddr) : State :=
  ⟨(((located b s a).regs.set 14 (-1)).set 17 0),casMem b s a⟩

def initialized (b : BootConfig) (s : State) (a : PAddr) : RegMap :=
  let q := (taken b s a).regs.set 14 (PcRel.upper prepPC method)
  (q.set 14 method).set 15 (metadata s >>> 32)

def shared (b : BootConfig) (s : State) (a : PAddr) := (initialized b s a).set 12 1

theorem prepRun (b : BootConfig) (s : State) (a : PAddr) :
    Early.run prepPC (taken b s a) prep imageBank =
      some (wordPC,⟨initialized b s a,casMem b s a⟩) := by
  apply Instruction.link (ops := rv_ops% prep) (by kernel_rfl)
  erw [core 14 (PcRel.upper prepPC method),Steps.addi method (by kernel_rfl),
    Segment.shr (metadata s >>> 32)]
  rfl

theorem shareRun (b : BootConfig) (a : PAddr) (ok : s.regs.get 13 = 0) :
    Early.run modePC ⟨initialized b s a,m⟩ (mode ++ release) imageBank =
      some (refPC,⟨shared b s a,m⟩) := by
  have yes : bcond .BEQ (s.regs.get 13) 0 = true := by rw [ok]; rfl
  apply Instruction.link (ops := (rv_ops% mode) ++ (rv_ops% release)) (by kernel_rfl)
  simp only [List.cons_append,List.nil_append]
  erw [branch (dest := sharePC) true (by decide +kernel) (by exact yes)
    (by kernel_rfl),literal 1]
  rfl

theorem kept (b : BootConfig) (s : State) (a : PAddr) :
    ∀ k : BitVec 5, k ∉ [11,12,14,15,16,17] → (shared b s a).get k = s.regs.get k := by
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hi
  simp only [shared,initialized,taken,located,upper,lower,checked,State.set,RegMap.set,
    RegMap.get,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,
    ite_eq_right h5,ite_eq_right h6]

theorem leaveRun (h : Ready b s a dst) (p : Plan b) :
    Early.run exitPC ⟨shared b s a,written b s a⟩ leave imageBank =
      some (jumpPc (s.regs.get 1),⟨shared b s a,Resolve.hitMemory dst a (written b s a)⟩) := by
  have edit := edits p h.frame s
  have byte := (edit.has h.output.byte).put (physical (dst+8)) 8 (Unused.cursor a)
  have ptr := edit.has h.output.ptr
  apply Instruction.link (ops := rv_ops% leave) (by kernel_rfl)
  erw [Segment.store (op := .sd) h.output.value ptr (Unused.cursor a)
      (congrArg (·+8) h.dest),
    Segment.store (op := .sb) h.output.tag byte 0 (by exact (BitVec.add_zero _).trans h.dest),
    jump (dest := jumpPc (s.regs.get 1)) (by rfl)]
  rfl

end M0.Runtime.Kspace.Table.Claim
