import M0.Certificates.Family.Queries.FindNext.Reservations.Spec

/-! Transfer each epilogue over the words preserved by structural
recursion, keeping the original mask and the caller's extra cells. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Reservations
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipReturn (Slot)
open Pattern (Arg Params Fact)
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

local instance activeReserveProof : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k limit depth stop m n : Nat}
  {s u : Model} {t q : Cut} {a : SiteInfo} {p : Params} {xs ys : Cells}

open Success (Stage Available)
variable {stage : Stage} {path : Path}

private theorem separate (dt : File) : Separate (Reserve.start dt).cells := by
  change Separate [⟨0x9de8,8,.ptr (Reserve.off dt)⟩,⟨0x9df0,8,.lit (Reserve.left dt)⟩]
  simp [Separate,Cell.disjoint]

theorem Walk.run (walk : Walk a img dt mask limit j) (frame : Frame a img dt)
    (code : (resumed stage a).checked deepWrite stage.blocks = true)
    (pre : Family.advance mask (Discover.data img dt) (Reserve.start dt) m = some t)
    (pc : t.pc = FindTail.descend)
    (args : Ready t.model a.stack a.cursor a.out a.key j limit)
    (saved : Available stage.shelf a p t.model.cells (subst Regs.init))
    (known : usable stage.shelf p = true)
    (observed : (resumed stage a).accepts p mask (Discover.data img dt) = true) :
    ∃ n q r, Family.advance mask (Discover.data img dt) (Reserve.start dt) n = some q ∧
      q.pc = stage.final.pc ∧ (subst r).get 3 = .reg 3 ∧
      Extends (Substitution.model (subst r) (stage.final.state.eval p)) q.model := by
  obtain ⟨_,_,_,route,tail⟩ := walk.ends
  obtain ⟨k,u,scan,resumePC,back,kept⟩ :=
    close route walk.fits frame tail walk.room pc args ((separate dt).advance pre)
  have start := maskCombine pre scan
  have small := Piece.instantiate_run (s:=resumed stage a) (p:=p)
    (σ:=subst u.model.regs) (d:=Discover.data img dt) code (discover_independent img dt _) observed
  have bigger := back.extend ((separate dt).advance start) (saved.keep kept) known
  obtain ⟨v,hit,ext⟩ := bigger.run small
  change Family.run mask (Discover.data img dt) FindTail.restore u.model stage.blocks = some (stage.final.pc,v) at hit
  let q := Cut.freeze stage.final.pc v
  have run : Family.advance mask (Discover.data img dt) u stage.blocks = some q := by
    rw [Family.advance,resumePC,hit,Option.map_some]
  refine ⟨_,q,u.model.regs,maskCombine start run,rfl,?_,?_⟩
  · exact (Registers.preservesGP (unmask start)).trans (by kernel_rfl)
  simp only [q,Cut.thaw]
  exact ext

theorem Path.execute {body fields first : Nat}
    (pads : RootFields.Padding.Pads dt mask body fields)
    (items : RootFields.Fields dt mask (Opening.limit dt) fields first)
    (left : Walk direct img dt mask (Opening.limit dt) first)
    (right : Walk aliases img dt mask (Opening.limit dt) first)
    (code : path.checked = true) (ok : path.accepts img dt mask p body = true) :
    ∃ n u, Family.advance mask (Discover.data img dt) (Reserve.start dt) n = some u ∧
      Reserve.empty u = true := by
  simp only [Path.checked,Path.accepts,Bool.and_eq_true,decide_eq_true_eq] at code ok
  obtain ⟨⟨⟨⟨safe,safe'⟩,opening⟩,firstCode⟩,second⟩ := code
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨initial,obs⟩,⟨pc,live⟩⟩,held⟩,known⟩,read⟩,ready⟩,slots⟩,fixed⟩,final⟩,post⟩ := ok
  have pre : Family.advance mask (Discover.data img dt) (Reserve.start dt) path.opening.blocks =
      some (path.opening.final.cut p) := by
    rw [Pattern.ISA.same_eq initial]
    exact Piece.correct (s:=path.opening.piece) (d:=Discover.data img dt) opening obs
  have thaw : (path.opening.final.cut p).model = path.opening.final.state.eval p := Cut.thaw _ _
  rw [←thaw] at live held
  have knownDesc := SkipProperty.argsDescriptor img dt
  have desc : SkipProperty.Descriptor (Discover.data img dt) dt :=
    ⟨knownDesc.text,knownDesc.size,knownDesc.beginAt,knownDesc.bytes⟩
  have src : SkipTail.Source (Discover.data img dt) dt := ⟨rfl,rfl,left.fits.small⟩
  obtain ⟨_,_,entry⟩ := RootFields.Padding.entry live
  obtain ⟨_,_,head,child,found,_,saved⟩ :=
    items.walk pads src left.fits.ro desc directSpace left.fits.signed pre pc entry
  obtain ⟨_,u,_,step,atPC,_,ext⟩ :=
    left.run directFrame firstCode head child found
      (saved.available safe (Available.first held)) known read
  obtain ⟨_,_,again⟩ := RootFields.Padding.entry ready.2
  obtain ⟨_,_,tail,retry,visited,_,retained⟩ :=
    items.walk pads src right.fits.ro desc aliasSpace right.fits.signed
      step (atPC.trans ready.1) (again.extend ext)
  obtain ⟨_,v,_,run,exit,gp,more⟩ :=
    right.run aliasesFrame second tail retry visited
      (retained.available safe' (nextShelf slots fixed ext)) fixed final
  exact ⟨_,v,run,Initrd.answer post exit gp more⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Reservations
