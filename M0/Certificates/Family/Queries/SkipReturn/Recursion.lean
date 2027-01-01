import M0.Certificates.Family.Queries.SkipReturn.Descent
import M0.DeviceTree.Ascii.Pop

/-! The two inductive calls are on the child forest and its sibling forest. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {xs ys zs : Cells} {sp cur : PAddr} {caller : Value} {c : Caller}
  {j k len mid stop limit depth : Nat} {key : Fdt.Name}

variable {initial : Bool}

private theorem rejoin
    (h : Output s (lower sp) cur (parent cur caller) j len)
    (room : 4 ≤ len) (small : len < 2^64) :
    ∃ t, Family.step mask d (jumpPc (parent cur caller).ra) s = some (afterChild,t) ∧
      At t sp cur caller j len false ∧ t.cells = s.cells := by
  obtain ⟨u,step,ret,ready,eq⟩ := wake (mask := mask) (d := d) h room small
  rw [lower_add] at ready
  have pc : jumpPc (parent cur caller).ra = resume :=
    Ascii.jump_eq (show resume.toNat % 2 = 0 by decide +kernel)
  rw [pc]
  exact ⟨u,step,⟨ready.toParent,by rw [eq]; exact ⟨h.ptr,h.left⟩,ret.left,fun _ => ready⟩,eq⟩

/-- Structural induction. Children execute at a deeper stack address.
The remaining siblings restart on the original frame with the advanced
cursor, and may repeat without consuming any further stack depth. -/
theorem Forest.execute {enabled : Bool} (forest : Forest dt mask limit j stop depth enabled)
    (src : Source d dt) (ro : MaskLiteral d)
    (size : limit ≤ dt.size) (signed : limit < 2^63)
    (frame : Frame d sp cur) (ok : Layout sp cur) (ord : SkipEnter.Order sp)
    (space : Space d sp cur depth) (slots : Saved s.cells sp c)
    (parsers : SkipEnter.Properties.Levels d dt mask cur caller limit enabled sp depth)
    (h : At s sp cur caller j (limit-j) initial) :
    ∃ n t, Family.run mask d (dispatch initial) s n = some (jumpPc c.ra,t) ∧
      Output t sp cur c (stop+4) (limit-stop-4) ∧ High s.regs t.regs ∧
      Protects s.cells t.cells sp cur := by
  induction forest generalizing initial s sp c with
  | done tail room =>
    exact ⟨_,terminal src frame ok slots h tail room signed⟩
  | @node j atPos mid stop depth enabled key tag name props children siblings childIH siblingIH =>
    have capacity := space
    rw [Space] at capacity
    obtain ⟨layer,lowerSpace⟩ := capacity
    have available := parsers
    rw [SkipEnter.Properties.Levels] at available
    obtain ⟨n,u,entry,ready,save,head,kept⟩ := descend src ro size frame layer h tag name props available.1 children
    obtain ⟨m,v,child,back,body,protectedChild⟩ := childIH (layer.frameAt frame) layer.layout layer.order
      lowerSpace save available.2 ready
    have room : mid+4+4 ≤ limit := by have := siblings.bounds; omega
    obtain ⟨w,step,restart,unchanged⟩ := rejoin (mask := mask) (d := d) back (by omega) (by omega)
    have safe : Protects s.cells w.cells (lower sp) cur := by
      rw [unchanged]; exact kept.trans protectedChild
    have live := safe.savedCaller layer ord ok slots
    rw [show limit-mid-4 = limit-(mid+4) by omega] at restart
    obtain ⟨k,t,rest,post,tail,retained⟩ := siblingIH frame ok ord space live parsers restart
    have high := ((head.trans body).trans (High.step step (by kernel_rfl))).trans tail
    refine ⟨n+m+(k+1),t,?_,post,high,(safe.up layer ord).trans retained⟩
    rw [show dispatch true = SkipEnter.inspect by rfl] at child
    rw [run_split,run_split,entry,Option.bind_some,child,Option.bind_some,
      Family.run,step,Option.bind_some]
    exact rest

/-- Property-free calls need no FDT descriptor or parser scratch space. -/
theorem Forest.run (forest : Forest dt mask limit j stop depth)
    (src : Source d dt) (ro : MaskLiteral d)
    (size : limit ≤ dt.size) (signed : limit < 2^63)
    (frame : Frame d sp cur) (ok : Layout sp cur) (ord : SkipEnter.Order sp)
    (space : Space d sp cur depth) (slots : Saved s.cells sp c)
    (h : At s sp cur caller j (limit-j) initial) :
    ∃ n t, Family.run mask d (dispatch initial) s n = some (jumpPc c.ra,t) ∧
      Output t sp cur c (stop+4) (limit-stop-4) ∧ Protects s.cells t.cells sp cur := by
  obtain ⟨n,t,run,out,_,kept⟩ := forest.execute src ro size signed frame ok ord space slots .none h
  exact ⟨n,t,run,out,kept⟩

end M0.Runtime.Reloc.Family.Queries.SkipReturn
