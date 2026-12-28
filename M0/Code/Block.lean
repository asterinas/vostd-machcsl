import M0.Runtime.Early.EarlyCheck

/-! Compare decoded sites with a relocatable instruction sequence. The
projection retains both PCs, including the size of compressed instructions.
All effects still come from Early.Act.run. -/
namespace M0.Early
open MachCSL

structure Instruction where
  pc : PAddr
  npc : PAddr
  act : Act

def Site.instruction (s : Site) : Instruction := ⟨s.pc, s.row.npc s.pc, s.act⟩

namespace Instruction

def execute (bank : RamBank) (pc : PAddr) (s : State) : List Instruction → Option (PAddr × State)
  | [] => some (pc,s)
  | i :: xs =>
    if pc = i.pc then
      (i.act.run i.pc i.npc s bank).bind fun q => execute bank q.1 q.2 xs
    else none

theorem project (bank : RamBank) (pc : PAddr) (s : State) (xs : List Site) :
    Early.run pc s xs bank = execute bank pc s (xs.map Site.instruction) := by
  induction xs generalizing pc s with
  | nil => rfl
  | cons i xs ih =>
    simp only [Early.run,List.map_cons,execute,Site.instruction,ih]

theorem link {bank : RamBank} {pc dest : PAddr} {s t : State} {xs : List Site}
    {ops : List Instruction} (shape : xs.map Site.instruction = ops)
    (proof : execute bank pc s ops = some (dest,t)) :
    Early.run pc s xs bank = some (dest,t) := by
  rw [project,shape,proof]

end Instruction
theorem run_chain {pc mid dest : PAddr} {s t u : State} {xs ys : List Site}
    {bank : RamBank} (left : Early.run pc s xs bank = some (mid,t))
    (right : Early.run mid t ys bank = some (dest,u)) :
    Early.run pc s (xs ++ ys) bank = some (dest,u) := by
  induction xs generalizing pc s with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj left)
    exact right
  | cons x xs ih =>
    rw [List.cons_append,Early.run]
    rw [Early.run] at left
    split at left
    · rename_i eq
      rw [ite_eq_left eq]
      obtain ⟨⟨q,v⟩,one,more⟩ := Option.bind_eq_some_iff.mp left
      exact Option.bind_eq_some_iff.mpr ⟨(q,v),one,ih more⟩
    contradiction

end M0.Early
