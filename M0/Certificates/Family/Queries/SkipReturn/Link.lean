import M0.Certificates.Family.Queries.SkipReturn.Recursion
import M0.Certificates.Family.Queries.SkipReturn.Decode

/-! From the existing argument-reader prefix, run the forest and return
to the saved caller. No per-node machine-code cuts enter this link. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

section
variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {xs ys zs : Cells} {sp cur : PAddr} {caller : Value} {c : Caller}
  {j k len mid stop limit depth : Nat} {key : Fdt.Name}

theorem Forest.append {pre entry : Cut} {m : Nat} {initial : Bool}
    (forest : Forest dt mask limit j stop depth)
    (src : Source d dt) (ro : MaskLiteral d)
    (size : limit ≤ dt.size) (signed : limit < 2^63)
    (trace : Cut.advance d pre m = some entry) (pc : entry.pc = dispatch initial)
    (frame : Frame d sp cur) (ok : Layout sp cur) (ord : SkipEnter.Order sp)
    (space : Space d sp cur depth) (slots : Saved entry.model.cells sp c)
    (h : At entry.model sp cur caller j (limit-j) initial) :
    ∃ n t, Cut.advance d pre (m+n) = some t ∧ t.pc = jumpPc c.ra ∧
      Output t.model sp cur c (stop+4) (limit-stop-4) ∧ Protects entry.model.cells t.model.cells sp cur := by
  obtain ⟨n,t,exec,out,mem⟩ :=
    forest.run src ro size signed frame ok ord space slots h
  have agree : Family.Compatible mask d d := ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  refine ⟨n,Cut.freeze (jumpPc c.ra) t,Cut.combine trace ?_,rfl,?_⟩
  · rw [Cut.advance,pc,agree.run_ok exec,Option.map_some]
  rw [Cut.thaw]
  exact ⟨out,mem⟩

end
section
local instance : Stack.Window := .whole

variable {mask : Mask} {dt : File} {sp cur : PAddr} {caller : Value} {c : Caller}
  {j stop limit depth : Nat} {initial : Bool}

/-- The output length is read from the caller's actual stack memory.
The extra run length is existentially produced by structural recursion. -/
theorem Forest.query [Board] {img : Image} {pa : PAddr} {fw m : Nat} {high : Bool} {entry : Cut}
    (forest : Forest dt mask limit j stop depth)
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ready : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (pre : Cut.advance (Reloc.Args.data img dt) (Reloc.Args.start dt) m = some entry)
    (pc : entry.pc = dispatch initial) (ro : MaskLiteral (Reloc.Args.data img dt))
    (size : limit ≤ dt.size) (small : dt.size < 2^64) (signed : limit < 2^63)
    (frame : Frame (Reloc.Args.data img dt) sp cur) (ok : Layout sp cur) (ord : SkipEnter.Order sp)
    (space : Space (Reloc.Args.data img dt) sp cur depth) (slots : Saved entry.model.cells sp c)
    (h : At entry.model sp cur caller j (limit-j) initial) :
    ∃ n r st, program.run i.config.ram KA.nodeFind (i.commonStart img) (m+n) =
        some (jumpPc c.ra,⟨r,Reloc.Args.memory i img st⟩) ∧
      r.get 1 = c.ra ∧ r.get 2 = sp+80 ∧ Early.read st (offset (cur+8)) 8 = addr (limit-stop-4) := by
  obtain ⟨n,t,path,done,out,_⟩ :=
    forest.append ⟨rfl,rfl,small⟩ ro size signed pre pc frame ok ord space slots h
  obtain ⟨e,u,run,_,mem⟩ := Reloc.Args.runTo i geom ready mapped path
  rw [done] at run
  refine ⟨n,t.model.regs.eval e,u,run,?_,?_,?_⟩
  · simp only [Regs.eval_get,out.ra,Value.eval]
  · simp only [Regs.eval_get,out.stack,Value.eval]
  have count := mem.lookup out.left.known
  rw [trunc8] at count
  exact count

end
end M0.Runtime.Reloc.Family.Queries.SkipReturn
