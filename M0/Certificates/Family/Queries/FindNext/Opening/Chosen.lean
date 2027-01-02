import M0.Certificates.Family.Queries.FindNext.Opening.Link
import M0.Certificates.Family.Queries.SkipProperty.Args

/-! Both `/chosen` lookups start at the same root fields. The first
prologue is supplied by the root contract. The second is reached from the matched
argument path and has its own live spill set. Neither contains a
`NodeProperty::parse` execution for a root field. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open Success (Available Shelf Entry MatchPath Prefix)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance argumentsWindow : Stack.Window := .whole

variable {a b : SiteInfo} {path : MatchPath} {p : Pattern.Params}
  {img : Image} {dt : File} {mask : Mask} {j start fieldsAt first limit n : Nat} {t : Cut}

/-- The comparison can start at any child reached by the structural
prefix. The stored words survive both root properties and siblings. -/
theorem Fields.resume {shelf : Shelf} {total prior : PAddr}
    (pads : Padding.Pads dt mask start fieldsAt) (fields : Fields dt mask limit fieldsAt first)
    (fit : Fits a img dt limit)
    (space : Space (Reloc.Args.data img dt) a)
    (before : Prefix a img dt mask limit first j)
    (pre : Family.advance mask (Reloc.Args.data img dt) (Reloc.Args.start dt) n = some t)
    (pc : t.pc = Padding.enter) (input : Padding.Entry t.model a start limit total prior)
    (clearance : clear a shelf = true) (slots : Available shelf a p t.model.cells) :
    ∃ m q, Entry a img dt mask limit j m q ∧ Available shelf a p q.model.cells := by
  obtain ⟨m,v,path,descend,ready,_,preserve⟩ :=
    fields.walk pads (d:=Reloc.Args.data img dt) ⟨rfl,rfl,fit.small⟩ fit.ro (SkipProperty.argsDescriptor img dt) space
      fit.signed pre pc input
  obtain ⟨_,_,entry,kept⟩ := before.follow (m:=m) (t:=v) ⟨path,descend,ready⟩
  exact ⟨_,_,entry,(preserve.available clearance slots).keep kept⟩

def checked (path : MatchPath) (a b : SiteInfo) :=
  path.checked a b && clear a path.args.shelf && clear b path.initrd.shelf

def accepts (path : MatchPath) (a b : SiteInfo) (p : Pattern.Params)
    (mask : Mask) (img : Image) (dt : File) (start j : Nat) :=
  let limit := Opening.limit dt
  decide (path.span.points a p j limit ∧ path.span.points b p j limit) &&
    path.args.accepts path.span a p mask img dt &&
    (decide (path.args.final.pc = Padding.enter) && Padding.fits (path.args.final.state.eval p) b start limit) &&
    Success.holds path.initrd.shelf b p (path.args.final.state.eval p).cells false &&
    path.initrd.accepts path.span b p mask img dt &&
    decide (path.initrd.returns p)

theorem trace (pads : Padding.Pads dt mask start fieldsAt)
    (fields : Fields dt mask (Opening.limit dt) fieldsAt first)
    (left : Fits a img dt (Opening.limit dt)) (right : Fits b img dt (Opening.limit dt))
    (argsSpace : Space (Reloc.Args.data img dt) a)
    (initrdSpace : Space (Reloc.Args.data img dt) b)
    (origin : ∃ n t total before,
      Family.advance mask (Reloc.Args.data img dt) (Reloc.Args.start dt) n = some t ∧
      t.pc = Padding.enter ∧ Padding.Entry t.model a start (Opening.limit dt) total before ∧
      Available path.args.shelf a p t.model.cells)
    (args : Prefix a img dt mask (Opening.limit dt) first j)
    (initrd : Prefix b img dt mask (Opening.limit dt) first j)
    (code : checked path a b = true)
    (accept : accepts path a b p mask img dt start j = true) :
    ∃ n, Family.Trace mask (Reloc.Args.data img dt) Reloc.Args.Final (Reloc.Args.start dt) n := by
  simp only [checked,Success.MatchPath.checked,Bool.and_eq_true] at code
  obtain ⟨⟨⟨firstCode,secondCode⟩,clearFirst⟩,clearSecond⟩ := code
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at accept
  obtain ⟨⟨⟨⟨⟨⟨ptr,ptr'⟩,observe⟩,resume⟩,stored'⟩,observe'⟩,exit⟩ := accept
  obtain ⟨_,_,_,_,lead,pc,live,stored⟩ := origin
  obtain ⟨_,_,entry,firstSaved⟩ :=
    fields.resume pads left argsSpace args lead pc live clearFirst stored
  obtain ⟨_,middle,pc',ext⟩ := Success.Stage.transfer firstCode entry ptr firstSaved observe
  obtain ⟨_,_,again⟩ := Padding.entry resume.2
  obtain ⟨_,_,chosen,lastSaved⟩ :=
    fields.resume pads right initrdSpace initrd middle (pc'.trans resume.1)
      (again.extend ext) clearSecond (Available.later stored' ext)
  exact ⟨_,Success.Stage.verify secondCode chosen ptr' lastSaved observe' exit⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields
