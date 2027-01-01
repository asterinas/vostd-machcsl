import M0.Certificates.Family.Queries.FindNext.Success.Parent

/-! Transfer the checked matched-call paths into an arbitrary surrounding execution. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Success
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance activeProof : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

open Pattern (Params)
variable {a b : SiteInfo} {p : Params} {r : Regs} {u : Model}
  {stage : Stage} {span : Span} {first : Nat}

/-- Checked successful match at a caller with its own stack-write
policy. Only the suspended words consumed by this stage are required. -/
theorem Stage.runAt [Stack.Window] {d : Data} {names : Regs} (fixed : Independent d)
    (seed : Pattern.ISA.Snapshot) (atEntry : seed.pc = FindTail.descend)
    (same : Piece.instantiate p (bind t.model.regs names) seed =
      Piece.instantiate p (bind t.model.regs names) (enter (span.window a) stage.shelf))
    (positive : 0 < stage.blocks)
    (code : (stage.fromSeed seed).checked d.writable stage.blocks = true)
    (pc : t.pc = FindTail.descend) (args : Ready t.model a.stack a.cursor a.out a.key j limit)
    (sep : Separate t.cells) (points : span.points a p j limit)
    (saved : Available stage.shelf a p t.model.cells names)
    (observed : (stage.fromSeed seed).accepts p mask d = true) :
    ∃ q, Family.advance mask d t stage.blocks = some q ∧ q.pc = stage.final.pc ∧
      Extends (Substitution.model (bind t.model.regs names) (stage.final.state.eval p)) q.model := by
  have small := Piece.instantiate_run (s:=stage.fromSeed seed) (p:=p)
    (σ:=bind t.model.regs names) (d:=d) code (fixed _) observed
  change Family.run mask d seed.pc (Piece.instantiate p (bind t.model.regs names) seed)
    stage.blocks = some (stage.final.pc,Piece.instantiate p (bind t.model.regs names) stage.final) at small
  rw [atEntry,same] at small
  have initial := extend (w:=span.window a) args sep
    saved points.1 points.2 rfl rfl rfl rfl
  obtain ⟨v,hit,ext⟩ := initial.run small
  change Family.run mask d FindTail.descend ⟨scratch t.model.regs names,t.model.cells⟩
    stage.blocks = some (stage.final.pc,v) at hit
  rw [scratchRun t.model names positive] at hit
  refine ⟨Cut.freeze stage.final.pc v,?_,rfl,?_⟩
  · rw [Family.advance,pc,hit,Option.map_some]
  rw [Cut.thaw]
  exact ext

theorem Stage.transfer (code : stage.checked span a = true)
    (pre : Entry a img dt mask limit j m t)
    (points : span.points a p j limit)
    (saved : Available stage.shelf a p t.model.cells)
    (observed : stage.accepts span a p mask img dt = true) :
    ∃ q, Family.advance mask (Reloc.Args.data img dt) (Reloc.Args.start dt) (m+stage.blocks) = some q ∧
      q.pc = stage.final.pc ∧
      Extends (Substitution.model (bind t.model.regs) (stage.final.state.eval p)) q.model := by
  obtain ⟨positive,code⟩ := Bool.and_eq_true_iff.mp code
  obtain ⟨q,run,pc,ext⟩ := Stage.runAt (d:=Reloc.Args.data img dt)
    (arguments_independent img dt) (enter (span.window a) stage.shelf) rfl rfl
    (of_decide_eq_true positive) code pre.pc pre.args (Separate.arguments pre.path)
    points saved observed
  exact ⟨q,maskCombine pre.path run,pc,ext⟩

open private M0.Runtime.Reloc.Family.Queries.FindNext.Opening.ready
  from M0.Certificates.Family.Queries.FindNext.Opening

theorem Stage.resume (ok : stage.ready b p first limit)
    (ext : Extends (Substitution.model r (stage.final.state.eval p)) s) :
    Ready s b.stack b.cursor b.out b.key first limit := by
  have live := M0.Runtime.Reloc.Family.Queries.FindNext.Opening.ready ok.2
  exact ⟨ext.get live.stack,ext.get live.result,ext.get live.cursor,
    ext.get live.device,ext.get live.count,ext.get live.child,
    ext.get live.path,ext.get live.width,ext.position live.pos⟩

open private M0.Runtime.Reloc.Family.Substitution.lookup from M0.Certificates.Family.Substitution

theorem Stage.returned (ok : stage.returns p)
    (gp : r.get 3 = .reg 3)
    (pc : t.pc = stage.final.pc)
    (ext : Extends (Substitution.model (bind r) (stage.final.state.eval p)) t.model) :
    Reloc.Args.Final t := by
  obtain ⟨exit,stack,global,dst,flag,base,tree,outer,empty⟩ := ok
  refine ⟨pc.trans exit,ext.get stack,?_,ext.get dst,ext.get flag,
    ext.get base,ext.get tree,ext.get outer,?_⟩
  · exact (ext.get global).trans gp
  have cell := M0.Runtime.Reloc.Family.Substitution.lookup (bind r) empty
  exact ext.sep.lookupOf (by decide) (ext.sub (member cell))

theorem Stage.verify (code : stage.checked span a = true)
    (pre : Entry a img dt mask limit j m t)
    (points : span.points a p j limit)
    (saved : Available stage.shelf a p t.model.cells)
    (observed : stage.accepts span a p mask img dt = true)
    (ok : stage.returns p) :
    Family.Trace mask (Reloc.Args.data img dt) Reloc.Args.Final (Reloc.Args.start dt) (m+stage.blocks) := by
  obtain ⟨q,path,pc,ext⟩ := stage.transfer code pre points saved observed
  exact traceOf path (stage.returned ok (Registers.gp (unmask pre.path)) pc ext)

end M0.Runtime.Reloc.Family.Queries.FindNext.Success
