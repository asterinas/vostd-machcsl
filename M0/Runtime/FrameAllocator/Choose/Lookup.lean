import M0.Runtime.FrameAllocator.Choose.Spec
import M0.Runtime.Metadata.Steps

/-! An address of zero has 64 trailing zeros. Other addresses read
a byte from the verified 64-entry De Bruijn table. -/
namespace M0.Runtime.FrameAllocator.Choose
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (Read core branch load)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {s : State} {lo bytes : PAddr} {first : Bool}

theorem scratch (loop : Split.Loop s first lo bytes) {d : Reg} {v : PAddr}
    (rd : d ∈ [10,12,13] := by decide) : Split.Loop (s.set d v) first lo bytes := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rd
  rcases rd with rfl | rfl | rfl
  all_goals
    exact ⟨⟨loop.sp,loop.gp,loop.size,loop.set,loop.sum,loop.flag,loop.one,loop.bias,
      loop.lock,loop.ones,loop.twos,loop.fours,loop.factor⟩,loop.arg⟩

theorem checkRun (arg : s.regs.get 11 = lo) :
    Early.run entry s check imageBank = some ((if lo = 0 then zeroPC else hashPC),s) := by
  apply Instruction.link (ops :=
    [⟨entry,hashPC,.core (.simple (.branch .BEQ 11 0 0x1e))⟩]) (by kernel_rfl)
  have cond : bcond .BEQ (s.regs.get 11) 0 = decide (lo = 0) := by
    rw [arg]
    by_cases eq : lo = 0#64 <;> simp [bcond,eq]
  erw [branch (dest := zeroPC) _ (by decide +kernel) (by exact cond) (by kernel_rfl)]
  simp only [decide_eq_true_eq]
  rfl

def product (lo : PAddr) := (-lo &&& lo)*Buddy.factor

def looked (s : State) (lo : PAddr) :=
  let t := ((s.set 10 (-lo)).set 10 (-lo &&& lo)).set 10 (product lo)
  let u := ((t.set 12 (hashPC+10+0x27000)).set 10 (Buddy.hash (-lo &&& lo))).set 12 Buddy.tableVA
  (u.set 10 (Buddy.hash (-lo &&& lo)+Buddy.tableVA)).set 10 lo.ctz

theorem hashRun (h : Ready s first lo bytes) (ne : lo ≠ 0) :
    Early.run hashPC s hash imageBank = some (spreadPC,looked s lo) := by
  obtain ⟨byte,word,value⟩ := h.lookup ne
  have neg : (0 : PAddr) - s.regs.get 11 = -lo := by rw [h.loop.arg]; exact BitVec.zero_sub _
  have bit : -lo &&& s.regs.get 11 = -lo &&& lo := by rw [h.loop.arg]
  have multiply : (-lo &&& lo) * s.regs.get 27 = product lo := by rw [h.loop.factor]; rfl
  apply Instruction.link (ops :=
    [⟨hashPC,hashPC+4,.core (.simple (.sub 10 0 11))⟩,
     ⟨hashPC+4,hashPC+6,.core (.simple (.and 10 10 11))⟩,
     ⟨hashPC+6,hashPC+10,.alu 10 (.mul 10 27)⟩,
     ⟨hashPC+10,hashPC+14,.core (.simple (.auipc 12 0x27))⟩,
     ⟨hashPC+14,hashPC+16,.core (.simple (.srli 10 10 58))⟩,
     ⟨hashPC+16,hashPC+20,.core (.simple (.addi 12 12 0x515))⟩,
     ⟨hashPC+20,hashPC+22,.core (.simple (.add 10 10 12))⟩,
     ⟨hashPC+22,hashPC+26,.load .lbu 10 10 0⟩,
     ⟨hashPC+26,zeroPC,.jump 0 6⟩]) (by kernel_rfl)
  erw [Steps.sub (-lo) (by exact neg),Segment.mask (-lo &&& lo) (by exact bit),
    Steps.alu (product lo) (by exact multiply),core 12 (hashPC+10+0x27000),
    Segment.shr (Buddy.hash (-lo &&& lo)),core 12 Buddy.tableVA,
    Segment.add (Buddy.hash (-lo &&& lo)+Buddy.tableVA),
    load (op := .lbu) word (by exact BitVec.add_zero _),Steps.jump spreadPC]
  rw [show Load.lbu.extend byte = lo.ctz from value]
  rfl

theorem addressRoute (h : Ready s first lo bytes) :
    ∃ t, Route address entry s spreadPC t ∧ Split.Loop t first lo bytes ∧
      t.regs.get 10 = lo.ctz ∧ t.mem = s.mem := by
  have test := checkRun h.loop.arg
  by_cases eq : lo = 0
  · rw [ite_eq_left eq] at test
    have run : Early.run zeroPC s zero imageBank = some (spreadPC,s.set 10 64) := by kernel_rfl
    exact ⟨_,(Route.exactRun test).append ((Route.exactRun run).right hash),
      scratch h.loop,
      by rw [eq]; kernel_rfl,rfl⟩
  rw [ite_eq_right eq] at test
  exact ⟨_,(Route.exactRun test).append ((Route.exactRun (hashRun h eq)).left zero),
    by unfold looked; repeat' first | exact h.loop | refine scratch ?_,rfl,rfl⟩

end M0.Runtime.FrameAllocator.Choose
