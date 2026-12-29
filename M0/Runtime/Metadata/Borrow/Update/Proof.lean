import M0.Runtime.Metadata.Borrow.Update.Spec
import M0.Runtime.Metadata.Borrow.Proof
import Batteries.Tactic.OpenPrivate

/-! The three writes occupy offsets 8, 9, and 16..23. The nine
doubleword saves begin at offset 24 and stay available for the return. -/
namespace M0.Runtime.Metadata.Borrow.Update
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)
open PadIntegral (core move)
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

def ops : List Instruction :=
  let p := Dive.returnPC
  [⟨p,p+4,.core (.simple (.addi 10 23 64))⟩,
   ⟨p+4,p+8,.store .sb 2 21 8⟩,
   ⟨p+8,p+12,.store .sb 2 10 9⟩,
   ⟨p+12,p+14,.store .sd 2 18 16⟩,
   ⟨p+14,p+16,.core (.simple (.addi 10 2 8))⟩,
   ⟨p+16,p+18,.core (.simple (.add 11 0 8))⟩,
   ⟨p+18,p+22,.core (.simple (.auipc 1 (PcRel.hi20 (p+18) fromReprPC)))⟩,
   ⟨p+22,p+26,.core (.jalr 1 1 (PcRel.lo12 (p+18) fromReprPC))⟩]

theorem linked : sites.map Site.instruction = ops := by kernel_rfl

variable {s t : State}

private theorem writeSlot {pc npc : PAddr} {m : Memory} {r : RegMap} {rest : List Instruction}
    {rt : Reg} {k : BitVec 12} {va : PAddr} (op : Store)
    (ok : legal va op.width imageBank = true) (h : Has m (physical va) op.width)
    (v : BitVec (8*op.width))
    (addr : r.get 2 + k.signExtend 64 = va := by rfl)
    (val : op.value (r.get rt) = v := by rfl) :
    execute imageBank pc ⟨r,m⟩ (⟨pc,npc,.store op 2 rt k⟩::rest) =
      execute imageBank npc ⟨r,put (physical va) op.width v m⟩ rest := by
  rw [execute,ite_eq_left rfl,Allocation.store (op := op) addr rfl ok h,Option.bind_some,val]

private theorem executeAll (h : Ready s) :
    execute imageBank Dive.returnPC s ops =
      some (fromReprPC,⟨result s.regs,packedMem s⟩) := by
  let sp := s.regs.get 2
  obtain ⟨a,b,c,_⟩ := h.layout
  have h₂ := h.second.put (area sp) 1 (tag s.regs)
  have h₃ := (h.page.put (area sp) 1 (tag s.regs)).put (flagPA sp) 1 (flags s.regs)
  unfold ops
  erw [core 10 (s.regs.get 23 + 64) (by
      simp only [Action.compute,computeSimple,applyWord_eq]; rfl),
    writeSlot .sb a h.first (tag s.regs),writeSlot .sb b h₂ (flags s.regs),
    writeSlot .sd c h₃ (s.regs.get 18),
    core 10 (s.regs.get 2 + 8) (by simp only [Action.compute,computeSimple,applyWord_eq]; rfl),
    move (s.regs.get 8),M0.Runtime.Metadata.Borrow.call fromReprPC]
  rfl

private theorem footprint (h : Ready s) :
    Writes s.mem (packedMem s) (area (s.regs.get 2)) 16 := by
  let sp := s.regs.get 2
  obtain ⟨_,_,_,f,p,_⟩ := h.layout
  change (flagPA sp).toNat = (area sp).toNat + 1 at f
  change (childPA sp).toNat = (area sp).toNat + 8 at p
  have one := Writes.store s.mem (area sp) 1 (tag s.regs)
  have two := Writes.store (put (area sp) 1 (tag s.regs) s.mem) (flagPA sp) 1 (flags s.regs)
  exact ((one.widen (Nat.le_refl _) (by omega)).trans (two.widen (by omega) (by omega))).trans
    ((Writes.store _ (childPA sp) 8 (s.regs.get 18)).widen (by omega) (by omega))

private theorem postOf (h : Ready s) (regs : t.regs = result s.regs)
    (mem : t.mem = packedMem s) : Post s t := by
  have sp : t.regs.get 2 = s.regs.get 2 := by rw [regs]; rfl
  have arg : t.regs.get 10 = t.regs.get 2 + 8 := by rw [regs]; rfl
  have writes : Writes s.mem t.mem (area (s.regs.get 2)) 16 := mem.symm ▸ footprint h
  obtain ⟨a,b,c,f,p,sep⟩ := h.layout
  have fc : apart (flagPA (s.regs.get 2)) 1 (area (s.regs.get 2)) 1 := by unfold apart; omega
  have pc : apart (childPA (s.regs.get 2)) 8 (area (s.regs.get 2)) 1 := by unfold apart; omega
  have pf : apart (childPA (s.regs.get 2)) 8 (flagPA (s.regs.get 2)) 1 := by unfold apart; omega
  refine ⟨regs,mem,sp,by rw [regs]; rfl,arg,by rw [regs]; rfl,?_,?_,?_,writes,?_⟩
  · rw [arg,sp,mem]
    exact ⟨a,other (other (same h.first _) fc _) pc _⟩
  · rw [arg,sp,mem,BitVec.add_assoc]
    exact ⟨b,other (same (h.second.put _ _ _) _) pf _⟩
  · rw [arg,sp,mem,BitVec.add_assoc]
    exact ⟨c,same ((h.page.put _ _ _).put _ _ _) _⟩
  intro r old
  refine ⟨sp.trans old.sp,?_⟩
  intro item hi
  rw [sp]
  have cell := old.saved item hi
  exact ⟨cell.1,writes.keep cell.2 (of_decide_eq_true (List.all_eq_true.mp sep item hi))⟩

theorem run (h : Ready s) :
    ∃ t, Early.run Dive.returnPC s sites imageBank = some (fromReprPC,t) ∧ Post s t :=
  ⟨_,Instruction.link linked (executeAll h),postOf h rfl rfl⟩

end M0.Runtime.Metadata.Borrow.Update
