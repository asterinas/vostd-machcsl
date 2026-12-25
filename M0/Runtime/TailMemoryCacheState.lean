import M0.Runtime.TailMemoryCacheData
import M0.Runtime.Execute

/-! Evaluation of ordinary sites against cached memory. The erasure
equations preserve the entire state on success, and failure on error. -/

namespace M0.Runtime.Replay.Cached
open MachCSL LeanRV64D M0.Bare M0.Mapped

structure State where
  regs : RegMap
  mem : Memory

def State.ofState (s : Early.State) : State := ⟨s.regs, s.mem.map Span.ofSpan⟩
def State.erase (s : State) : Early.State := ⟨s.regs, view s.mem⟩

@[simp] theorem State.erase_ofState (s : Early.State) : (ofState s).erase = s := by
  simp [ofState, erase, view, List.map_map, Function.comp_def]

def erase (q : PAddr × State) := (q.1, q.2.erase)

def act (pc npc : Addr) (s : State) (a : Early.Act) (bank : RamBank) :
    Option (Addr × State) := match a with
  | .core x => (x.compute pc npc s.regs [] bank).map fun (pf, t) => (pf, ⟨t.regs, s.mem⟩)
  | .alu d op => if d = 0#5 then none else some (npc, ⟨s.regs.set d (op.value s.regs), s.mem⟩)
  | .load op d rs k =>
    let va := Early.effective s.regs rs k
    if d != 0#5 && Early.legal va op.width bank then
      (read (Early.physical va) op.width s.mem).map fun v =>
        (npc, ⟨s.regs.set d (op.extend v), s.mem⟩)
    else none
  | .store op rs rt k =>
    let va := Early.effective s.regs rs k
    if Early.legal va op.width bank then
      (store (Early.physical va) op.width (op.value (s.regs.get rt)) s.mem).map fun m =>
        (npc, ⟨s.regs, m⟩)
    else none
  | .jump d k =>
    let pf := pc + BitVec.signExtend 64 k
    if pf.toNat % 2 = 0 then some (pf, if d = 0#5 then s else ⟨s.regs.set d npc, s.mem⟩)
    else none

theorem act_eq (pc npc : Addr) (s : State) (a : Early.Act) (bank : RamBank) :
    (act pc npc s a bank).map erase = a.run pc npc s.erase bank := by
  cases a with
  | core x =>
    simp only [act, Early.Act.run, Option.map_map]
    rfl
  | alu d op =>
    rw [act, Early.Act.run]
    split <;> rfl
  | jump d k =>
    simp only [act, Early.Act.run]
    split
    · split <;> rfl
    rfl
  | load op d rs k =>
    simp only [act, Early.effective, Early.Act.run, Early.Load.run, withWord_eq, applyWord_eq,
      State.erase, read_eq]
    split <;> rename_i h <;> simp only [h, ite_true, Option.map_none, Option.map_map] <;> rfl
  | store op rs rt k =>
    simp only [act, Early.effective, Early.Act.run, Early.Store.run, withWord_eq, applyWord_eq,
      State.erase]
    split
    · rename_i hl
      simp only [hl, ite_true]
      have eq := store_eq (Early.physical (Early.effective s.regs rs k)) op.width
        (op.value (s.regs.get rt)) s.mem
      have h := congrArg (Option.map fun m => (npc, Early.State.mk s.regs m)) eq
      simp only [Option.map_map] at h ⊢
      exact h.symm
    rename_i hl
    simp only [hl]
    rfl

def block (pc : Addr) (s : State) (xs : List Early.Site) (bank : RamBank) :
    Option (Addr × State) := match xs with
  | [] => some (pc, s)
  | i :: rest =>
    if pc = i.pc then
      (act i.pc (i.row.npc i.pc) s i.act bank).bind fun q => block q.1 q.2 rest bank
    else none

theorem block_eq (pc : Addr) (s : State) (xs : List Early.Site) (bank : RamBank) :
    (block pc s xs bank).map erase = Early.run pc s.erase xs bank := by
  induction xs generalizing pc s with
  | nil => rfl
  | cons i rest ih =>
    rw [block, Early.run]
    split
    · rw [← act_eq]
      cases act i.pc (i.row.npc i.pc) s i.act bank with
      | none => rfl
      | some q => exact ih q.1 q.2
    rfl

end M0.Runtime.Replay.Cached
