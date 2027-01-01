import M0.Certificates.Family.Queries.SkipReturn.Search.Retry

/-! Return through find_node and use its caller's test on the next
sibling. There is no concrete cut between the two invocations. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn.Search
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

section
variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {xs ys zs : Cells} {sp cur out : PAddr} {caller : Value} {c : Caller}
  {j k len mid stop limit depth : Nat} {key : Fdt.Name}

variable {initial : Bool}

theorem append {a b : Cut} {m : Nat} (forest : Forest dt mask limit j stop depth)
    (src : Source d dt) (ro : MaskLiteral d) (size : limit ≤ dt.size) (signed : limit < 2^63)
    (pre : Cut.advance d a m = some b) (pc : b.pc = dispatch initial)
    (frame : Frame d sp cur) (ok : Layout sp cur) (order : SkipEnter.Order sp)
    (space : Space d sp cur depth) (slots : Saved b.model.cells sp c)
    (h : At b.model sp cur caller j (limit-j) initial)
    (ctx : Context d b.model.cells sp cur out c)
    (room : stop+8 ≤ limit) (word : Word dt mask (stop+4) 1) :
    ∃ n t, Cut.advance d a (m+n+5) = some t ∧ t.pc = FindTail.descend ∧
      Slot t.model.cells (out+0) (.lit 0) ∧
      SkipEnter.Position t.model.cells cur (stop+4) (limit-stop-4) ∧
      Parent t.model b.model.cells sp cur out := by
  obtain ⟨n,u,path,back,post,kept⟩ :=
    forest.append src ro size signed pre pc frame ok order space slots h
  obtain ⟨v,run,miss,pos,parent,_⟩ := ctx.continueAt src ok post kept (by omega) (by omega) word
  have agree : Family.Compatible mask d d := ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  refine ⟨n,Cut.freeze FindTail.descend v,Cut.combine path ?_,rfl,?_⟩
  · rw [Cut.advance,back,agree.run_ok run,Option.map_some]
  rw [Cut.thaw]
  exact ⟨miss,pos,parent⟩

end
section
local instance : Stack.Window := .whole
variable {mask : Mask} {dt : File} {sp cur out : PAddr} {caller : Value} {c : Caller}
  {j stop limit depth : Nat} {initial : Bool}

/-- The enclosing call accepts an immediately adjacent sibling. Its
cursor length is checked against memory after the return and reload. -/
theorem query [Board] {img : Image} {pa : PAddr} {fw m : Nat} {high : Bool} {entry : Cut}
    (forest : Forest dt mask limit j stop depth)
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ready : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (pre : Cut.advance (Reloc.Args.data img dt) (Reloc.Args.start dt) m = some entry)
    (pc : entry.pc = dispatch initial) (ro : MaskLiteral (Reloc.Args.data img dt))
    (size : limit ≤ dt.size) (small : dt.size < 2^64) (signed : limit < 2^63)
    (frame : Frame (Reloc.Args.data img dt) sp cur) (ok : Layout sp cur) (ord : SkipEnter.Order sp)
    (space : Space (Reloc.Args.data img dt) sp cur depth) (slots : Saved entry.model.cells sp c)
    (h : At entry.model sp cur caller j (limit-j) initial)
    (ctx : Context (Reloc.Args.data img dt) entry.model.cells sp cur out c)
    (room : stop+8 ≤ limit) (word : Word dt mask (stop+4) 1) :
    ∃ n r st, program.run i.config.ram KA.nodeFind (i.commonStart img) (m+n+5) =
        some (FindTail.descend,⟨r,Reloc.Args.memory i img st⟩) ∧
      Early.read st (offset out) 8 = 0 ∧ Early.read st (offset (cur+8)) 8 = addr (limit-stop-4) := by
  obtain ⟨n,t,path,pc,miss,pos,_⟩ := append forest ⟨rfl,rfl,small⟩ ro size signed pre pc
    frame ok ord space slots h ctx room word
  obtain ⟨e,u,run,_,mem⟩ := Reloc.Args.runTo i geom ready mapped path
  rw [pc] at run
  have absent := mem.lookup miss.known
  have count := mem.lookup pos.left.known
  rw [show out + 0 = out from BitVec.add_zero _,trunc8] at absent
  rw [trunc8] at count
  exact ⟨n,t.model.regs.eval e,u,run,absent,count⟩

end
end M0.Runtime.Reloc.Family.Queries.SkipReturn.Search
