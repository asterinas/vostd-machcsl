import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.PageEntry.Spec
import M0.Runtime.Metadata.Borrow.Encode.Proof
import M0.Runtime.Metadata.Borrow.Segment.Steps

/-! Dispatch on tag 2, load all three attribute bytes and check the
published ISA record with the actual load and acquire fence. -/
namespace M0.Runtime.Metadata.Borrow.PageEntry
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)
open PadIntegral (core adjust branch)
open Encode (localSP)
open Update (fromReprPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 1450000

def inputOps : List Instruction :=
  let p := start
  [⟨p,p+4,.core (.simple (.auipc 11 (PcRel.hi20 p KA.isaExtensions)))⟩,
   ⟨p+4,p+8,.core (.simple (.addi 11 11 (PcRel.lo12 p KA.isaExtensions)))⟩,
   ⟨p+8,p+12,.load .lbu 12 10 0x1⟩,
   ⟨p+12,p+16,.load .lbu 14 10 0x2⟩,
   ⟨p+16,p+20,.load .lbu 13 10 0x3⟩,
   ⟨p+20,p+22,.load .ld 10 10 0x8⟩,
   ⟨p+22,p+26,.load .lb 15 11 0x10⟩,
   ⟨p+26,p+28,.core (.simple (.addi 16 0 0x2))⟩,
   ⟨p+28,p+32,.core (.fence 0 2 3 0 0)⟩,
   ⟨p+32,p+36,.core (.simple (.branch .BNE 15 16 0xd8))⟩]

theorem inputDecoded : input.map Site.instruction = inputOps := by kernel_rfl

theorem selectDecoded : select.map Site.instruction = Encode.ops.take 6 := by kernel_rfl

def selected (r : RegMap) := ((r.set 2 (localSP r)).set 11 2).set 12 1
def loaded (r : RegMap) (a : PAddr) (exec : Bool) :=
  let x := ((selected r).set 11 KA.isaExtensions).set 12 4
  let y := ((x.set 14 ((perms exec).setWidth 64)).set 13 2).set 10 a
  (y.set 15 2).set 16 2

variable {s : State} {a : PAddr} {ext : BitVec 8} {exec : Bool}

theorem dispatch (h : Ready s a ext exec) :
    Early.run fromReprPC s select imageBank =
      some (start,⟨selected s.regs,Encode.saved s⟩) := by
  apply Instruction.link selectDecoded
  simp only [Encode.ops,List.take_succ_cons,List.take_zero]
  erw [adjust (localSP s.regs) (by rfl),
    Segment.store (op := .sd) h.hi h.linkSlot (s.regs.get 1),
    PadIntegral.load (op := .lbu) (x := 2) h.tag (by
      change s.regs.get 10 + 0 = _; exact BitVec.add_zero _),
    branch (dest := (rv_next% fromReprPC [22])) false (by decide +kernel) (by rfl) (by kernel_rfl),
    core 12 1,branch (dest := start) true (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

theorem readInputs (h : Ready s a ext exec) :
    Early.run start ⟨selected s.regs,Encode.saved s⟩ input imageBank =
      some (compute,⟨loaded s.regs a exec,Encode.saved s⟩) := by
  apply Instruction.link inputDecoded
  unfold inputOps
  erw [core 11 (PcRel.upper start KA.isaExtensions),core 11 KA.isaExtensions,RegMap.set_set_same,
    PadIntegral.load (op := .lbu) (x := 4) h.cache,
    PadIntegral.load (op := .lbu) (x := perms exec) h.perms,
    PadIntegral.load (op := .lbu) (x := 2) h.extra,
    PadIntegral.load (op := .ld) (x := a) h.page,
    PadIntegral.load (op := .lb) (x := 2) h.armed,core 16 2]
  rw [execute,ite_eq_left rfl]
  cases exec <;> rfl

end M0.Runtime.Metadata.Borrow.PageEntry
