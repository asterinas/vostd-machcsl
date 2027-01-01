import M0.Runtime.Metadata.Borrow.PageEntry.Input

/-! The A/D policy depends on the ISA byte. The mapper supplies cache
policy 4, so neither path needs the uncached-memory extension lookup. -/
namespace M0.Runtime.Metadata.Borrow.PageEntry
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)
open PadIntegral (core adjust branch)
open Encode (localSP)
open Update (fromReprPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 1450000

def logicOps : List Instruction :=
  let p := compute
  [⟨p,p+2,.core (.simple (.slli 14 14 0x8))⟩,
   ⟨p+2,p+4,.core (.simple (.slli 13 13 0x10))⟩,
   ⟨p+4,p+6,.core (.or 12 12 14)⟩,
   ⟨p+6,p+8,.core (.or 12 12 13)⟩,
   ⟨p+8,p+12,.load .lbu 16 11 0xb⟩,
   ⟨p+12,p+16,.core (.simple (.srli 13 12 0x6))⟩,
   ⟨p+16,p+20,.core (.simple (.srli 14 12 0xe))⟩,
   ⟨p+20,p+24,.core (.simple (.srli 15 12 0xc))⟩,
   ⟨p+24,p+28,.core (.andi 13 13 0x200)⟩,
   ⟨p+28,p+32,.core (.andi 14 14 0x100)⟩,
   ⟨p+32,p+36,.core (.andi 15 15 0x30)⟩,
   ⟨p+36,p+40,.core (.simple (.srli 17 12 0x5))⟩,
   ⟨p+40,p+44,.core (.simple (.srli 5 12 0x7))⟩,
   ⟨p+44,p+48,.core (.andi 6 16 0x10)⟩,
   ⟨p+48,p+52,.core (.andi 16 17 0xc0)⟩,
   ⟨p+52,p+56,.core (.andi 17 5 0xe)⟩,
   ⟨p+56,p+60,.core (.simple (.branch .BEQ 6 0 0xa))⟩]

theorem logicDecoded : logic.map Site.instruction = logicOps := by kernel_rfl

def setADOps : List Instruction :=
  let p := preset
  [⟨p,p+4,.core (.simple (.addi 5 0 0xc1))⟩,
   ⟨p+4,p+6,.jump 0 0x4⟩]

theorem setADDecoded : setAD.map Site.instruction = setADOps := by kernel_rfl

def noADOps : List Instruction :=
  let p := clear
  [⟨p,p+2,.core (.simple (.addi 5 0 0x1))⟩]

theorem noADDecoded : noAD.map Site.instruction = noADOps := by kernel_rfl

def flagsOps : List Instruction :=
  let p := merge
  [⟨p,p+2,.core (.or 14 14 15)⟩,
   ⟨p+2,p+6,.core (.or 15 16 17)⟩,
   ⟨p+6,p+8,.core (.or 14 14 15)⟩,
   ⟨p+8,p+12,.core (.or 15 13 5)⟩,
   ⟨p+12,p+16,.core (.andi 13 12 0xff)⟩,
   ⟨p+16,p+20,.core (.or 12 14 15)⟩,
   ⟨p+20,p+22,.core (.simple (.branch .BEQ 13 0 0x24))⟩,
   ⟨p+22,p+24,.core (.simple (.addi 11 0 0x4))⟩,
   ⟨p+24,p+28,.core (.simple (.branch .BEQ 13 11 0x3a))⟩]

theorem flagsDecoded : flags.map Site.instruction = flagsOps := by kernel_rfl

def branchPC (ad : Bool) := if !ad then clear else preset
def baseBits (ad : Bool) : PAddr := if ad then 0xc1 else 1

def tested (r : RegMap) (a : PAddr) (ext : BitVec 8) (exec : Bool) :=
  let x := (((loaded r a exec).set 14 (if exec then 0x700 else 0x300)).set 13 0x20000).set 12 (if exec then 0x20704 else 0x20304)
  let y := (((x.set 16 (ext.setWidth 64)).set 13 (if exec then 0x81c else 0x80c)).set 14 8).set 15 0x20
  let z := (((y.set 13 0).set 14 0).set 15 0x20).set 17 (if exec then 0x1038 else 0x1018)
  (((z.set 5 (if exec then 0x40e else 0x406)).set 6 (ext.setWidth 64 &&& 16)).set 16 0).set 17 (if exec then 14 else 6)

def combined (r : RegMap) (a : PAddr) (ext : BitVec 8) (ad : Bool) (exec : Bool) :=
  let u := (tested r a ext exec).set 5 (baseBits ad)
  let v := (((u.set 14 0x20).set 15 (if exec then 14 else 6)).set 14 (if exec then 0x2e else 0x26)).set 15 (baseBits ad)
  ((v.set 13 4).set 12 (bits ad exec)).set 11 4

variable {s : State} {a : PAddr} {ext : BitVec 8} {exec : Bool}

theorem testAD (h : Ready s a ext exec) :
    Early.run compute ⟨loaded s.regs a exec,Encode.saved s⟩ logic imageBank =
      some (branchPC (enabled ext),⟨tested s.regs a ext exec,Encode.saved s⟩) := by
  have pick : (ext.setWidth 64 &&& 16 == 0) = !(enabled ext) := by simp [enabled,bne]
  apply Instruction.link logicDecoded
  unfold logicOps
  erw [core 14 (if exec then 0x700 else 0x300) (by cases exec <;> kernel_rfl),core 13 0x20000,core 12 (if exec then 0x704 else 0x304) (by cases exec <;> kernel_rfl),core 12 (if exec then 0x20704 else 0x20304) (by cases exec <;> kernel_rfl),RegMap.set_set_same,
    PadIntegral.load (op := .lbu) (x := ext) h.isa,
    core 13 (if exec then 0x81c else 0x80c) (by cases exec <;> kernel_rfl),core 14 8 (by cases exec <;> kernel_rfl),core 15 0x20 (by cases exec <;> kernel_rfl),core 13 0 (by cases exec <;> kernel_rfl),core 14 0 (by cases exec <;> kernel_rfl),core 15 0x20 (by cases exec <;> kernel_rfl),
    core 17 (if exec then 0x1038 else 0x1018) (by cases exec <;> kernel_rfl),core 5 (if exec then 0x40e else 0x406) (by cases exec <;> kernel_rfl),core 6 (ext.setWidth 64 &&& 16)
      (by simp only [Action.compute,checkedWrite,applyWord_eq]; rfl),
    core 16 0 (by cases exec <;> kernel_rfl),core 17 (if exec then 14 else 6) (by cases exec <;> kernel_rfl),branch (dest := clear) (!(enabled ext)) (by decide +kernel)
      (by exact pick) (by kernel_rfl)]
  rfl

theorem chooseAD (ad : Bool) (m : Memory) (r : RegMap) :
    Early.run (branchPC ad) ⟨r,m⟩ (pathAD ad) imageBank =
      some (merge,⟨r.set 5 (baseBits ad),m⟩) := by
  cases ad
  · apply Instruction.link noADDecoded
    kernel_rfl
  apply Instruction.link setADDecoded
  kernel_rfl

theorem combine (m : Memory) (r : RegMap) (a : PAddr) (ext : BitVec 8) (ad : Bool) (exec : Bool) :
    Early.run merge ⟨(tested r a ext exec).set 5 (baseBits ad),m⟩ flags imageBank =
      some (check,⟨combined r a ext ad exec,m⟩) := by
  apply Instruction.link flagsDecoded
  unfold flagsOps
  erw [core 14 0x20 (by cases exec <;> kernel_rfl),core 15 (if exec then 14 else 6) (by cases exec <;> kernel_rfl),core 14 (if exec then 0x2e else 0x26) (by cases exec <;> kernel_rfl),core 15 (baseBits ad) (by cases ad <;> kernel_rfl),
    core 13 4 (by cases exec <;> kernel_rfl),core 12 (bits ad exec) (by cases exec <;> cases ad <;> kernel_rfl)]
  cases exec <;> kernel_rfl

end M0.Runtime.Metadata.Borrow.PageEntry
