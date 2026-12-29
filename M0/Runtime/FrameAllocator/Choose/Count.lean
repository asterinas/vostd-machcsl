import M0.Code.Advance
import M0.Runtime.FrameAllocator.Choose.Lookup

/-! Check the shift/OR cascade and the parallel byte count against the
decoded operations. The arithmetic interpretation is in Buddy.Order. -/
namespace M0.Runtime.FrameAllocator.Choose
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (core)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {s : State} {lo bytes x : PAddr} {first : Bool}

private theorem merge {pc npc : PAddr} {m : Memory} {r : RegMap} {xs : List Instruction}
    {bank : RamBank} (v : PAddr) (eq : r.get 12 ||| r.get 13 = v := by rfl) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.or 12 12 13)⟩::xs) =
      execute bank npc ⟨r.set 12 v,m⟩ xs := by
  apply core
  simp only [Action.compute,checkedWrite,applyWord_eq,eq]
  rfl

def stage (bytes : PAddr) (i : Nat) := Buddy.spread (bytes >>> 12) i

def pair (s : State) (bytes : PAddr) (i : Nat) :=
  (s.set 13 (stage bytes i >>> (2 ^ i : Nat))).set 12 (stage bytes (i+1))

def spreadState (s : State) (bytes : PAddr) :=
  let a := pair (s.set 12 (stage bytes 0)) bytes 0
  let b := pair (pair a bytes 1) bytes 2
  pair (pair (pair b bytes 3) bytes 4) bytes 5

theorem spreadRun (reg : s.regs.get 8 = bytes) :
    Early.run spreadPC s spread imageBank = some (countPC,spreadState s bytes) := by
  have a : s.regs.get 8 >>> 12 = stage bytes 0 := by rw [reg]; rfl
  have b : s.regs.get 8 >>> 13 = stage bytes 0 >>> (2^0 : Nat) := by
    rw [reg]
    apply BitVec.eq_of_toNat_eq
    simp only [stage,Buddy.spread,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul]
  apply Instruction.link (ops :=
    [⟨spreadPC,(rv_next% spreadPC [1]),.core (.simple (.srli 12 8 12))⟩,
     ⟨(rv_next% spreadPC [1]),(rv_next% spreadPC [2]),.core (.simple (.srli 13 8 13))⟩,
     ⟨(rv_next% spreadPC [2]),(rv_next% spreadPC [3]),.core (.or 12 12 13)⟩,
     ⟨(rv_next% spreadPC [3]),(rv_next% spreadPC [4]),.core (.simple (.srli 13 12 2))⟩,
     ⟨(rv_next% spreadPC [4]),(rv_next% spreadPC [5]),.core (.or 12 12 13)⟩,
     ⟨(rv_next% spreadPC [5]),(rv_next% spreadPC [6]),.core (.simple (.srli 13 12 4))⟩,
     ⟨(rv_next% spreadPC [6]),(rv_next% spreadPC [7]),.core (.or 12 12 13)⟩,
     ⟨(rv_next% spreadPC [7]),(rv_next% spreadPC [8]),.core (.simple (.srli 13 12 8))⟩,
     ⟨(rv_next% spreadPC [8]),(rv_next% spreadPC [9]),.core (.or 12 12 13)⟩,
     ⟨(rv_next% spreadPC [9]),(rv_next% spreadPC [10]),.core (.simple (.srli 13 12 16))⟩,
     ⟨(rv_next% spreadPC [10]),(rv_next% spreadPC [11]),.core (.or 12 12 13)⟩,
     ⟨(rv_next% spreadPC [11]),(rv_next% spreadPC [12]),.core (.simple (.srli 13 12 32))⟩,
     ⟨(rv_next% spreadPC [12]),countPC,.core (.or 12 12 13)⟩]) (by kernel_rfl)
  erw [Segment.shr (stage bytes 0) (by exact a),
    Segment.shr (stage bytes 0 >>> (2^0 : Nat)) (by exact b),merge (stage bytes 1),
    Segment.shr (stage bytes 1 >>> 2),merge (stage bytes 2),
    Segment.shr (stage bytes 2 >>> 4),merge (stage bytes 3),
    Segment.shr (stage bytes 3 >>> 8),merge (stage bytes 4),
    Segment.shr (stage bytes 4 >>> 16),merge (stage bytes 5),
    Segment.shr (stage bytes 5 >>> 32),merge (stage bytes 6)]
  rfl

def countState (s : State) (n : PAddr) :=
  let v := ~~~n
  let a := (v >>> 1) &&& Buddy.mask1
  let b := v - a
  let c := (b &&& Buddy.mask2) + ((b >>> 2) &&& Buddy.mask2)
  let d := c + (c >>> 4)
  let u := (((s.set 12 v).set 13 (v >>> 1)).set 13 a).set 12 b
  let t := (((u.set 13 (b >>> 2)).set 12 (b &&& Buddy.mask2)).set 13 ((b >>> 2) &&& Buddy.mask2)).set 12 c
  (((t.set 13 (c >>> 4)).set 12 d).set 12 (d &&& Buddy.mask4)).set 12 (Buddy.byteCount v)

theorem countRun (loop : Split.Loop s first lo bytes) (reg : s.regs.get 12 = x) :
    Early.run countPC s count imageBank = some (orderPC,countState s x) := by
  let v := ~~~x
  let a := (v >>> 1) &&& Buddy.mask1
  let b := v - a
  let c := (b &&& Buddy.mask2) + ((b >>> 2) &&& Buddy.mask2)
  let d := c + (c >>> 4)
  have complement : s.regs.get 12 ^^^ BitVec.allOnes 64 = v := by rw [reg,BitVec.xor_allOnes]
  have one : (v >>> 1) &&& s.regs.get 23 = a := by rw [loop.ones]
  have two : b &&& s.regs.get 24 = b &&& Buddy.mask2 := by rw [loop.twos]
  have two' : (b >>> 2) &&& s.regs.get 24 = (b >>> 2) &&& Buddy.mask2 := by rw [loop.twos]
  have four : d &&& s.regs.get 25 = d &&& Buddy.mask4 := by rw [loop.fours]
  have sum : (d &&& Buddy.mask4) * s.regs.get 18 = Buddy.byteCount v := by rw [loop.sum]; rfl
  apply Instruction.link (ops :=
    [⟨countPC,(rv_next% countPC [1]),.alu 12 (.xori 12 0xfff)⟩,
     ⟨(rv_next% countPC [1]),(rv_next% countPC [2]),.core (.simple (.srli 13 12 1))⟩,
     ⟨(rv_next% countPC [2]),(rv_next% countPC [3]),.core (.simple (.and 13 13 23))⟩,
     ⟨(rv_next% countPC [3]),(rv_next% countPC [4]),.core (.simple (.sub 12 12 13))⟩,
     ⟨(rv_next% countPC [4]),(rv_next% countPC [5]),.core (.simple (.srli 13 12 2))⟩,
     ⟨(rv_next% countPC [5]),(rv_next% countPC [6]),.core (.simple (.and 12 12 24))⟩,
     ⟨(rv_next% countPC [6]),(rv_next% countPC [7]),.core (.simple (.and 13 13 24))⟩,
     ⟨(rv_next% countPC [7]),(rv_next% countPC [8]),.core (.simple (.add 12 12 13))⟩,
     ⟨(rv_next% countPC [8]),(rv_next% countPC [9]),.core (.simple (.srli 13 12 4))⟩,
     ⟨(rv_next% countPC [9]),(rv_next% countPC [10]),.core (.simple (.add 12 12 13))⟩,
     ⟨(rv_next% countPC [10]),(rv_next% countPC [11]),.core (.simple (.and 12 12 25))⟩,
     ⟨(rv_next% countPC [11]),orderPC,.alu 12 (.mul 12 18)⟩]) (by kernel_rfl)
  erw [Steps.alu v (by exact complement),Segment.shr (v >>> 1),Segment.mask a (by exact one),
    Steps.sub b,Segment.shr (b >>> 2),Segment.mask (b &&& Buddy.mask2) (by exact two),
    Segment.mask ((b >>> 2) &&& Buddy.mask2) (by exact two'),Segment.add c,
    Segment.shr (c >>> 4),Segment.add d,Segment.mask (d &&& Buddy.mask4) (by exact four),
    Steps.alu (Buddy.byteCount v) (by exact sum)]
  rfl

end M0.Runtime.FrameAllocator.Choose
