import M0.Code.Advance
import M0.Runtime.Metadata.Scan.Clamp
import M0.Runtime.Metadata.Scan.Stage

/-! Compute a pair of differences, then the negative byte offset used
by the shared test. If both are empty the next pool is examined without
a call. No assumption that the low pool has any remainder is needed. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open FrameMeta (metaSP)
open PadIntegral (branch)
open Steps (addi sub)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

def checkOps : List Instruction :=
  let p := freshPC
  [⟨p,p+4,.core (.simple (.branch .BEQ 24 20 0x108))⟩]

theorem checkDecoded : check.map Site.instruction = checkOps := by kernel_rfl

def spillOps : List Instruction :=
  let p := rv_next% freshPC [9]
  stageOps p ++
  [⟨p+8,p+12,.core (.simple (.sub 16 21 24))⟩,
   ⟨p+12,p+14,.jump 0 0x6⟩]

theorem spillDecoded : spill.map Site.instruction = spillOps := by kernel_rfl

def bumpOps : List Instruction :=
  let p := rv_next% freshPC [15]
  [⟨p,p+2,.core (.simple (.addi 14 14 0x10))⟩,
   ⟨p+2,p+4,.core (.simple (.addi 16 16 0xff0))⟩]

theorem bumpDecoded : bump.map Site.instruction = bumpOps := by kernel_rfl

def splitPool (m : Model) (k : Pool) (s : State) : State :=
  ⟨(Clamp.result m k s.regs).set 16 k.countdown,install s.mem (locals m k)⟩

def highPair (m : Model) (s : State) : State :=
  ⟨((Clamp.result m .high s.regs).set 14 Pool.high.index).set 16 Pool.high.countdown,s.mem⟩

variable {s : State} {m : Model} {k : Pool}

theorem checkRun {v : PAddr} (h : Constants s.regs) (offset : s.regs.get 24 = v) :
    Early.run freshPC s check imageBank =
      some (if v == 32 then donePC else (rv_next% freshPC [1]),s) := by
  have cond : bcond .BEQ (s.regs.get 24) (s.regs.get 20) = (v == 32) := by
    rw [offset,h.cap]
    rfl
  apply Instruction.link checkDecoded
  unfold checkOps
  erw [branch (dest := donePC) (v == 32) (by decide +kernel) (by exact cond) (by kernel_rfl)]
  rfl

private theorem spillRun (h : Header m k s) (inputs : Inputs m s.mem) :
    Early.run (rv_next% freshPC [9]) ⟨Clamp.result m k s.regs,s.mem⟩ spill imageBank =
      some (testPC,splitPool m k s) := by
  have count : s.regs.get 21 - s.regs.get 24 = k.countdown := by
    rw [h.first,h.offset]; rfl
  apply Instruction.link spillDecoded
  unfold spillOps
  erw [stage (s := ⟨Clamp.result m k s.regs,s.mem⟩) (k := k) (rv_next% freshPC [9])
      inputs h.sp rfl rfl rfl rfl,sub k.countdown (by exact count),Steps.jump testPC]
  rfl

theorem difference (h : Header m k s) (inputs : Inputs m s.mem) :
    ∃ t, Route firstPool freshPC s testPC t ∧ Progress s t ∧ Pair m k t := by
  have first := checkRun h.toConstants h.offset
  rw [ite_eq_right (show ¬(k.offset == 32) = true by cases k <;> decide)] at first
  have mid := Clamp.run (again := false) (k := k) inputs h.base h.stop
    (by rw [h.ptr]; rfl) (by rw [h.ptr]; exact BitVec.add_zero _)
  have full := ((Route.exactRun first).append mid).append (Route.exactRun (spillRun h inputs))
  exact ⟨_,full,⟨StackStores.footprint _ (locals m k) scratch 112,rfl,rfl,rfl⟩,
    ⟨h.sp,h.pools,h.buffer,h.cap,h.first,h.last⟩,h.base,h.stop,rfl,rfl,rfl,rfl,h.ptr,rfl⟩

theorem retry (h : Pair m .low s) (inputs : Inputs m s.mem) :
    Route nextPool (rv_next% againPC [1]) s testPC (highPair m s) ∧
    Progress s (highPair m s) ∧ Pair m .high (highPair m s) := by
  have mid := Clamp.run (again := true) (k := .high) inputs h.base h.stop
    (by rw [h.ptr]; decide +kernel) (by rw [h.ptr]; decide +kernel)
  have step : Early.run (rv_next% freshPC [15]) ⟨Clamp.result m .high s.regs,s.mem⟩ bump imageBank =
      some (testPC,highPair m s) := by
    have ptr : s.regs.get 14 + 16 = Pool.high.index := by rw [h.ptr]; decide +kernel
    have count : s.regs.get 16 + (-16) = Pool.high.countdown := by rw [h.count]; decide +kernel
    apply Instruction.link bumpDecoded
    unfold bumpOps
    erw [addi Pool.high.index (by exact ptr),addi Pool.high.countdown (by exact count)]
    rfl
  exact ⟨mid.append (.exactRun step),⟨.refl ..,rfl,rfl,rfl⟩,
    ⟨h.sp,h.pools,h.buffer,h.cap,h.first,h.last⟩,h.base,h.stop,rfl,rfl,rfl,rfl,rfl,rfl⟩

end M0.Runtime.Metadata.Scan
