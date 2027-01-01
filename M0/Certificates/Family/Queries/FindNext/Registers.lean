import M0.Certificates.Family.Transport
import M0.Runtime.Early.EarlyPreserve

/-! A register unused as a destination stays unchanged through every symbolic run. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

namespace Registers
variable {pc npc pf : PAddr} {k rd : Reg} {d : Data} {r v : Regs} {u : Model}
  {p : Replay.Program} {n : Nat}

def keeps (k : Reg) : Replay.Program → Bool
  | .leaf b => Early.keeps k (b.sites.getD [])
  | .fork _ a b => keeps k a && keeps k b

private theorem block {b : Replay.Piece} {xs : List Site}
    (ok : keeps k p = true) (atPC : p.lookup pc = some b) (code : b.sites = some xs) :
    Early.keeps k xs = true := by
  induction p with
  | leaf h =>
    rw [Replay.Program.lookup] at atPC
    split at atPC <;> try contradiction
    cases atPC
    rw [keeps,code,Option.getD_some] at ok
    exact ok
  | fork pivot left right ihl ihr =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [Replay.Program.lookup] at atPC
    split at atPC
    · exact ihl a atPC
    exact ihr b atPC

private theorem set (r : Regs) (x : Value) (ne : (k != rd) = true) :
    (r.set rd x).get k = r.get k := by
  simp only [Regs.get,Regs.set,ite_eq_right (bne_iff_ne.mp ne)]

private theorem write {x : Option Value} (ne : (k != rd) = true)
    (hit : Regs.write npc r rd x = some (pf,v)) : v.get k = r.get k := by
  rw [Regs.write] at hit
  split at hit <;> try contradiction
  obtain ⟨y,_,eq⟩ := Option.bind_eq_some_iff.mp hit
  rw [Value.force_eq] at eq
  cases eq
  exact set r y ne

private theorem simple {op : Bare.Op} (safe : simpleKeeps k op = true)
    (hit : Regs.simple pc npc r op = some (pf,v)) : v.get k = r.get k := by
  cases op <;> simp only [Regs.simple,simpleKeeps] at hit safe <;> try contradiction
  case branch =>
    split at hit <;> try contradiction
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq; rfl
  all_goals exact write safe hit

private theorem core {op : Action} (safe : coreKeeps k op = true)
    (hit : Regs.core pc npc r op = some (pf,v)) : v.get k = r.get k := by
  cases op <;> simp only [Regs.core,coreKeeps] at hit safe <;> try contradiction
  case simple => exact simple safe hit
  case fence =>
    split at hit <;> try contradiction
    cases hit; rfl
  case jalr =>
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    split
    · rfl
    exact set _ _ safe
  all_goals exact write safe hit

variable [Stack.Window]

private theorem act {op : Act} (safe : op.keeps k = true)
    (hit : Reloc.act d pc npc s op = some (pf,u)) : u.regs.get k = s.regs.get k := by
  cases op <;> rw [Reloc.act] at hit
  case core =>
    obtain ⟨⟨_,_⟩,step,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq; exact core safe step
  case alu =>
    split at hit <;> try contradiction
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq; exact set _ _ safe
  case load =>
    split at hit <;> try contradiction
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq; exact set _ _ safe
  case store =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq; rfl
  case jump =>
    dsimp only at hit
    split at hit <;> try contradiction
    cases hit
    split
    · rfl
    exact set _ _ safe

theorem sites {code : List Site} (ok : Early.keeps k code = true)
    (hit : Reloc.sites d pc s code = some (pf,u)) : u.regs.get k = s.regs.get k := by
  induction code generalizing pc s with
  | nil => cases hit; rfl
  | cons i xs ih =>
    simp only [Early.keeps,List.all_cons,Bool.and_eq_true] at ok
    rw [Reloc.sites] at hit
    split at hit <;> try contradiction
    obtain ⟨⟨_,_⟩,step,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact (ih ok.2 rest).trans (act ok.1 step)

theorem run (ok : keeps k p = true)
    (hit : Reloc.run p d pc s n = some (pf,u)) : u.regs.get k = s.regs.get k := by
  induction n generalizing pc s with
  | zero => cases hit; rfl
  | succ n ih =>
    rw [Reloc.run] at hit
    obtain ⟨⟨_,_⟩,head,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,found,steps⟩ := Option.bind_eq_some_iff.mp head
    obtain ⟨_,code,exec⟩ := Option.bind_eq_some_iff.mp steps
    exact (ih rest).trans (sites (block ok found code) exec)

omit [Stack.Window] in
private theorem noGP : keeps 3 program = true := by
  kernel_rfl

omit [Stack.Window] in
private theorem noTP : keeps 4 program = true := by
  kernel_rfl

theorem fixed (path : Family.run mask d pc s n = some (pf,u)) :
    u.regs.get 3 = s.regs.get 3 ∧ u.regs.get 4 = s.regs.get 4 := by
  have eq : Family.Compatible mask d d := ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  exact ⟨run noGP (eq.run_ok path),run noTP (eq.run_ok path)⟩

theorem preservesTP {c : Cut} (path : Cut.advance d c n = some t) :
    t.model.regs.get 4 = c.model.regs.get 4 :=
  run noTP (Cut.correct path)

theorem preservesGP {c : Cut} (path : Cut.advance d c n = some t) :
    t.model.regs.get 3 = c.model.regs.get 3 :=
  run noGP (Cut.correct path)

/-- No instruction in the linked symbolic dispatcher writes gp, including
the blocks reached inside a skipped subtree. -/
theorem gp (path : Cut.advance d (Reloc.Args.start dt) n = some t) :
    t.model.regs.get 3 = .reg 3 := by
  rw [preservesGP path]
  rfl

end Registers

end M0.Runtime.Reloc.Family.Queries.FindNext
