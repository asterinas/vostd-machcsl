import M0.Runtime.Kspace.Table.Enter.Spec
import M0.Runtime.Kspace.Table.Clear.Proof

/-! Prepare the first root entry and its induction invariant. The four
caller slots can be moved together anywhere in the boot stack. -/
namespace M0.Runtime.Kspace.Table.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (core literal move)
open Pool.Transfer (Slots)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s : State} {a sp : PAddr}

theorem layout (d : Nat) (al : d % 8 = 0) (hi : d+32 ≤ initStackSize) : Layout (Stack.addr d) := by
  have a := Slots.slot d al (by omega)
  have b := Slots.slot (d+8) (by omega) (by omega)
  have c := Slots.slot (d+16) (by omega) (by omega)
  have e := Slots.slot (d+24) (by omega) (by omega)
  rw [← Stack.plus] at b c e
  refine ⟨a.1,b.1,c.1,e.1,?_,?_,?_⟩
  · exact b.2.trans (by rw [a.2,Nat.add_assoc])
  · exact c.2.trans (by rw [a.2,Nat.add_assoc])
  exact e.2.trans (by rw [a.2,Nat.add_assoc])

def started (s : State) (a sp : PAddr) : State :=
  let r := (((s.regs.set 20 (ord 256)).set 21 (offset 256)).set 22 sp).set 23 512
  ⟨r,put (physical sp) 8 (Slot.va a 0) s.mem⟩

theorem setupRun (h : Ready s a sp) :
    Early.run entry s setup imageBank = some (loopPC,started s a sp) := by
  apply Instruction.link (ops := rv_ops% setup) (by kernel_rfl)
  have shift : s.regs.get 19 <<< (11:Nat) = offset 256 := by rw [h.one]; rfl
  erw [literal (ord 256),Segment.shl (offset 256) (by exact shift),
    Segment.store (op := .sd) h.layout.root.1 (h.space h.layout.root.2) (Slot.va a 0)
      (by change s.regs.get 2 + 0#64 = sp; rw [BitVec.add_zero,h.stack]) (by exact h.descriptor),
    move sp (by exact h.stack),literal 512]
  rfl

theorem setupLive (h : Ready s a sp) : Live (started s a sp) a sp 256 :=
  ⟨h.stack,h.delta,h.one,rfl,rfl,rfl,rfl,
    ⟨h.layout.root.1,same (h.space h.layout.root.2) _⟩,h.layout,fun ok => (h.space ok).put ..⟩

theorem setupWrites (s : State) (a sp : PAddr) :
    Writes s.mem (started s a sp).mem (physical sp) 32 :=
  (Writes.store s.mem (physical sp) 8 (Slot.va a 0)).widen (Nat.le_refl _) (by omega)

theorem setupKeeps (s : State) (a sp : PAddr) (k : BitVec 5) (hk : k ∉ [20,21,22,23]) :
    (started s a sp).regs.get k = s.regs.get k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨p,q,r,v⟩ := hk
  simp only [started,RegMap.get,RegMap.set,ite_eq_right p,ite_eq_right q,ite_eq_right r,ite_eq_right v]

end M0.Runtime.Kspace.Table.Enter
