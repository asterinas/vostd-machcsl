import M0.Runtime.Kspace.Table.DirectMap.Empty.Spec

/-! All four conditional branches take their forward edges. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Empty
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (branch load)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s : State} {d : Nat}

def checked (s : State) := (((s.set 10 0).set 10 0).set 10 0).set 10 0

/-- The same conditional cleanup also occurs after the second cursor.
Only the four taken branch targets move. -/
def checks (pc : PAddr) : List Instruction :=
  [⟨pc, pc+2, .load .ld 10 2 48⟩,
   ⟨pc+2, pc+4, .core (.simple (.branch .BEQ 10 0 12))⟩,
   ⟨pc+14, pc+16, .load .ld 10 2 64⟩,
   ⟨pc+16, pc+18, .core (.simple (.branch .BEQ 10 0 12))⟩,
   ⟨pc+28, pc+30, .load .ld 10 2 80⟩,
   ⟨pc+30, pc+32, .core (.simple (.branch .BEQ 10 0 12))⟩,
   ⟨pc+42, pc+44, .load .ld 10 2 96⟩,
   ⟨pc+44, pc+46, .core (.simple (.branch .BEQ 10 0 12))⟩]

theorem executeAt {pc : PAddr} {xs : List Site} (h : Ready s d)
    (even : pc.toNat % 2 = 0) (shape : xs.map Site.instruction = checks pc) :
    Early.run pc s xs imageBank = some (pc+56,checked s) := by
  have addr (i : Nat) : s.regs.get 2 + BitVec.ofNat 64 (48 + 16 * i) = Drop.tag d i := by
    rw [h.stack,Drop.tag,Drop.base,BitVec.ofNat_add,← BitVec.add_assoc]
    rfl
  apply Instruction.link shape
  unfold checks
  erw [load (op := .ld) (x := 0) (h.empty 0 (by decide)) (by exact addr 0),
    branch (dest := pc+14) true (by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide),Nat.add_mod,even]; rfl) (by rfl),
    load (op := .ld) (x := 0) (h.empty 1 (by decide)) (by exact addr 1),
    branch (dest := pc+28) true (by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide),Nat.add_mod,even]; rfl) (by rfl),
    load (op := .ld) (x := 0) (h.empty 2 (by decide)) (by exact addr 2),
    branch (dest := pc+42) true (by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide),Nat.add_mod,even]; rfl) (by rfl),
    load (op := .ld) (x := 0) (h.empty 3 (by decide)) (by exact addr 3),
    branch (dest := pc+56) true (by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide),Nat.add_mod,even]; rfl) (by rfl)]
  rfl

theorem execute (h : Ready s d) :
    Early.run entry s sites imageBank = some (exitPC,checked s) :=
  executeAt (pc := entry) h (by decide +kernel) (by kernel_rfl)

theorem post (s : State) : Post s (checked s) := by
  refine ⟨rfl,?_,rfl⟩
  intro k hk
  simp only [checked,State.set,RegMap.get,RegMap.set,ite_eq_right hk]

end M0.Runtime.Kspace.Table.DirectMap.Empty
