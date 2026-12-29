import M0.Runtime.Metadata.Borrow.Leaf.Spec
import M0.Runtime.Metadata.Borrow.Pack.Proof
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic
import Batteries.Tactic.OpenPrivate

/-! Build a leaf at the same argument location used for pointers. SW
writes the four discriminant and attribute bytes before the address. -/
namespace M0.Runtime.Metadata.Borrow.Leaf
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Unwind (rootSP)
open PadIntegral (Read)
open M0.Early.Instruction (execute)
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

set_option maxRecDepth 65536
set_option maxHeartbeats 1450000

def argsOps : List Instruction :=
  let p := entry
  [⟨p,p+2,.core (.simple (.addi 20 20 0x1))⟩,
   ⟨p+2,p+4,.core (.simple (.add 19 19 24))⟩,
   ⟨p+4,p+6,.load .ld 10 2 0x10⟩,
   ⟨p+6,p+8,.store .sw 2 10 0x68⟩,
   ⟨p+8,p+10,.store .sd 2 19 0x70⟩,
   ⟨p+10,p+12,.core (.simple (.addi 10 2 0x68))⟩,
   ⟨p+12,p+14,.core (.simple (.addi 11 0 0x1))⟩,
   ⟨p+14,p+18,.core (.simple (.auipc 1 (PcRel.hi20 (p+14) KA.pteFromRepr)))⟩,
   ⟨p+18,p+22,.core (.jalr 1 1 (PcRel.lo12 (p+14) KA.pteFromRepr))⟩]

theorem argsDecoded : args.map Site.instruction = argsOps := by kernel_rfl

def kind : BitVec 32 := Setup.leafFlags.setWidth 32
def tagPA := physical (rootSP+104)
def pagePA := physical (rootSP+112)
def argMem (m : Memory) (a : PAddr) := put pagePA 8 a (put tagPA 4 kind m)

def assemble (r : RegMap) (a : PAddr) :=
  let u := (r.set 20 (r.get 20 + 1)).set 19 a
  ((u.set 10 (rootSP+104)).set 11 1).set 1 storePC

def prepared (s : State) (a : PAddr) : State := ⟨assemble s.regs a,argMem s.mem a⟩

structure Prepared (s t : State) (a word : PAddr) : Prop where
  regs : t.regs = assemble s.regs a
  ready : PageEntry.Ready t a (byte word)
  writes : Writes s.mem t.mem tagPA 16

variable {s : State} {a pa n word : PAddr} {bank : RamBank}

theorem Ready.tag (h : Ready bank s a pa n word) : Has s.mem tagPA 4 :=
  Segment.narrow (n := 8) (by apply h.space; decide +kernel) (by decide)

theorem Ready.payload (h : Ready bank s a pa n word) :
    Has (put tagPA 4 kind s.mem) pagePA 8 :=
  by apply Has.put; apply h.space; decide +kernel

theorem Ready.pair (h : Ready bank s a pa n word) :
    Report.Word (argMem s.mem a) tagPA 4 kind ∧
    Report.Word (argMem s.mem a) pagePA 8 a ∧ Writes s.mem (argMem s.mem a) tagPA 16 :=
  Segment.pair h.tag h.payload (by decide) (by decide +kernel)

theorem build (h : Ready bank s a pa n word) :
    Early.run entry s args imageBank = some (Update.fromReprPC,prepared s a) := by
  apply Instruction.link argsDecoded
  have flags : Read imageBank s.mem (s.regs.get 2+16) 8 Setup.leafFlags := by
    rw [h.sp]; exact h.flags
  unfold argsOps
  erw [PadIntegral.core 20 (s.regs.get 20 + 1)
      (by simp only [Action.compute,computeSimple,applyWord_eq]; rfl),
    Segment.add a (by exact h.address),
    PadIntegral.load (op := .ld) (x := Setup.leafFlags) flags,
    Segment.store (op := .sw) (va := rootSP+104) (by decide +kernel) h.tag kind
      (by change s.regs.get 2 + 104 = _; rw [h.sp]),
    Segment.store (op := .sd) (va := rootSP+112) (by decide +kernel) h.payload a
      (by change s.regs.get 2 + 112 = _; rw [h.sp]),
    PadIntegral.core 10 (s.regs.get 2+104)
      (by simp only [Action.compute,computeSimple,applyWord_eq]; rfl),
    RegMap.set_set_same,PadIntegral.literal 1,
    M0.Runtime.Metadata.Borrow.call Update.fromReprPC,RegMap.set_set_same]
  rw [h.sp]
  rfl

end M0.Runtime.Metadata.Borrow.Leaf
