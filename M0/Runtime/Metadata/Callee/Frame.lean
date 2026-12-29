import M0.Runtime.Metadata.StackStores

/-! The compressed prologues reserve different frame sizes but save
the same thirteen registers relative to the incoming stack pointer.
The caller checks the actual immediates and static write locations. -/
namespace M0.Runtime.Metadata.Callee.Frame
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

def slots (size : BitVec 12) : Saves :=
  Borrow.callee.map fun c => (c.1,c.2 - (224-size))

def Saved (size : BitVec 12) (sp : PAddr) (r : RegMap) (m : Memory) : Prop :=
  ∀ c ∈ slots size, Read imageBank m (sp + c.2.signExtend 64) 8 (r.get c.1)

def pushOps (size : BitVec 12) (pc : PAddr) : List Instruction :=
  ⟨pc,pc+2,.core (.simple (.addi 2 2 (-size)))⟩ :: (storeOps (pc+2) (slots size) ++ [])

def writes (size : BitVec 12) (sp : PAddr) (r : RegMap) := assignments (r.set 2 sp) (slots size)

def pushed (size : BitVec 12) (sp : PAddr) (s : State) : State :=
  ⟨s.regs.set 2 sp,install s.mem (writes size sp s.regs)⟩

def locations (size : BitVec 12) (sp : PAddr) :=
  (slots size).map fun c => sp + c.2.signExtend 64

def first (size : BitVec 12) (sp : PAddr) := physical (sp + (size-104).signExtend 64)

structure Layout (size : BitVec 12) (sp : PAddr) : Prop where
  ready : (locations size sp).all (fun v => decide (legal v 8 imageBank = true ∧
    (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical v) 8 = true)) = true
  bounds : (locations size sp).all (fun v => decide ((first size sp).toNat ≤ (physical v).toNat ∧
    (physical v).toNat+8 ≤ (first size sp).toNat+104)) = true
  apart : (locations size sp).Pairwise Borrow.disjoint

variable {s : State} {sp pc : PAddr} {size : BitVec 12}

theorem run {xs : List Site} (decoded : xs.map Site.instruction = pushOps size pc)
    (ptr : s.regs.get 2 + (-size).signExtend 64 = sp) (space : Walk.StackSpace s.mem)
    (layout : Layout size sp) :
    Early.run pc s xs imageBank = some (pc+28,pushed size sp s) := by
  have cells := StackStores.ready (assignments (s.regs.set 2 sp) (slots size)) space layout.ready
  apply Instruction.link decoded
  unfold pushOps
  erw [PadIntegral.adjust sp ptr,Borrow.push cells]
  rw [BitVec.add_assoc]
  rfl

theorem footprint (s : State) (layout : Layout size sp) :
    Writes s.mem (pushed size sp s).mem (first size sp) 104 :=
  StackStores.footprint _ (writes size sp s.regs) _ _ layout.bounds

theorem valid (size : BitVec 12) : ∀ c ∈ slots size, c.1 ≠ 0 ∧ c.1 ≠ 2 := by
  intro c mem
  obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
  exact (by decide +kernel : ∀ z ∈ Borrow.callee, z.1 ≠ 0 ∧ z.1 ≠ 2) x hit

theorem saved (space : Walk.StackSpace s.mem) (layout : Layout size sp) :
    Saved size sp s.regs (pushed size sp s).mem := by
  have cells := StackStores.ready (writes size sp s.regs) space layout.ready
  intro item hit
  have index := (valid size item hit).2
  have value : (s.regs.set 2 sp).get item.1 = s.regs.get item.1 := by
    simp only [RegMap.get,RegMap.set,ite_eq_right index]
  have word := Borrow.saved cells layout.apart
    ((s.regs.set 2 sp).get 2 + item.2.signExtend 64,(s.regs.set 2 sp).get item.1)
    (List.mem_map_of_mem hit)
  rw [value] at word
  exact ⟨(cells _ (List.mem_map_of_mem (f := Prod.fst)
    (List.mem_map_of_mem (f := fun c : Reg × BitVec 12 =>
      ((s.regs.set 2 sp).get 2 + c.2.signExtend 64,(s.regs.set 2 sp).get c.1)) hit))).1,word⟩

theorem Saved.keep {r : RegMap} {m t : Memory} {a : PAddr} {n : Nat} (h : Saved size sp r m)
    (edit : Writes m t a n)
    (sep : (slots size).all (fun c =>
      decide (apart a n (physical (sp+c.2.signExtend 64)) 8)) = true := by decide +kernel) :
    Saved size sp r t := by
  intro c hit
  have w := h c hit
  exact ⟨w.1,edit.keep w.2 (of_decide_eq_true (List.all_eq_true.mp sep c hit))⟩

end M0.Runtime.Metadata.Callee.Frame
