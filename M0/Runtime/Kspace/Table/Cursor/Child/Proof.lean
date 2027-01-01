import M0.Runtime.Kspace.Table.Cursor.Child.Index

/-! When the endpoints share one slot, the cursor tests the validity
bit in the still-empty child page before entering its lock routine. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {bank : RamBank} {s t u v : State} {a lo hi source limit : PAddr}
    {d i : Nat} {x : BitVec 32} {stop : Bool}

open PadIntegral (branch move)
open Pool.Transfer.Caller (andi)

def located (s : State) (a : PAddr) (i : Nat) :=
  let q := ((s.set 20 2).set 10 2).set 11 16
  let q := (q.set 11 18).set 11 21
  ((q.set 12 (direct a)).set 13 (BitVec.ofNat 64 (8 * i))).set 12 (wordAt (direct a) i)

private theorem locateAt (h : Ready s a lo hi) (pos : s.regs.get 18 = BitVec.ofNat 64 (slot lo)) :
    Early.run samePC s locate imageBank = some (loadPC,located s a (slot lo)) := by
  have va : s.regs.get 9 + s.regs.get 26 = direct a := by
    rw [h.pointer,h.base,BitVec.add_comm]
    rfl
  apply Instruction.link (ops := rv_ops% locate) (by kernel_rfl)
  erw [Steps.addi 2 (by change s.regs.get 20 + (-2) = _; rw [h.top]; rfl),
    andi 2 (by exact (show (2 : PAddr) &&& 255 = 2 by decide +kernel)),Segment.shl 16,Segment.add 18,Steps.addi 21,
    Segment.add (direct a) (by exact va),Segment.shl (BitVec.ofNat 64 (8 * slot lo)) (by change s.regs.get 18 <<< 3 = _; rw [pos]; exact scale (slotLt lo)),
    Segment.add (wordAt (direct a) (slot lo))]
  rfl

theorem locateRun (h : Ready s a lo hi) :
    Early.run samePC (compared s lo hi) locate imageBank =
      some (loadPC,located (compared s lo hi) a (slot lo)) :=
  locateAt (lo := lo) (hi := hi) ⟨h.pointer,h.start,h.last,h.top,h.level,h.base⟩ rfl

def loaded (s : State) := (s.set 12 0).set 13 0

theorem readRun (h : Memset.Region bank a 4096) (bound : i < 512)
    (address : s.regs.get 12 = wordAt (direct a) i) :
    Early.run loadPC (Memset.lend s a 4096 (fun _ => 0)) read bank =
      some (emptyPC,Memset.lend (loaded s) a 4096 (fun _ => 0)) := by
  have pte := Enter.loaded h bound s.mem (fun _ => 0)
  rw [Enter.selectedZero] at pte
  apply Instruction.link (ops := rv_ops% read) (by kernel_rfl)
  unfold Memset.lend
  erw [Segment.deref pte (by exact address),andi 0 (by exact (show (0 : PAddr) &&& 1 = 0 by decide +kernel)),Find.acquire,
    branch (dest := emptyPC) true (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

theorem emptyRun (low : s.regs.get 10 = 2) :
    Early.run emptyPC s empty imageBank = some (takePC,s.set 27 2) := by
  apply Instruction.link (ops := rv_ops% empty) (by kernel_rfl)
  erw [move 2 low,Steps.jump takePC]
  rfl

def lower (s : State) (a lo hi : PAddr) :=
  (loaded (located (compared s lo hi) a (slot lo))).set 27 2

theorem lowerPost (s : State) (a lo hi : PAddr) : Probed s (lower s a lo hi) lo true := by
  refine ⟨?_,rfl,fun _ => ⟨rfl,rfl⟩⟩
  intro k leave
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at leave
  obtain ⟨l,r,p,q,i,j,f⟩ := leave
  simp only [lower,loaded,located,compared,State.set,RegMap.get,RegMap.set,ite_eq_right l,
    ite_eq_right r,ite_eq_right p,ite_eq_right q,ite_eq_right i,ite_eq_right j,ite_eq_right f]


end M0.Runtime.Kspace.Table.Cursor.Child
