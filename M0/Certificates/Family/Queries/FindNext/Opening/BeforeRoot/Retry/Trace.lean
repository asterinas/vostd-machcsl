import M0.Certificates.Family.Queries.FindNext.Opening.Chosen
import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Retry.Link

/-! Both calls use the same proved leading NOP sequence, root fields and
sibling order. The observation at the transition contains no pre-root scan. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
local instance retryTraceWindow : Stack.Window := .whole

namespace Retry
open Success (Available MatchPath Prefix)

variable {path : MatchPath} {p : Pattern.Params}
  {img : Image} {dt : File} {mask : Mask} {j fieldsAt first : Nat}

def accepts (path : MatchPath) (p : Pattern.Params)
    (mask : Mask) (img : Image) (dt : File) (j : Nat) :=
  let limit := Opening.limit dt
  let after := path.args.final.state.eval p
  decide (path.span.points Success.arguments p j limit ∧ path.span.points Success.initrd p j limit) &&
    path.args.accepts path.span Success.arguments p mask img dt &&
    (decide (path.args.final.pc = setup) && positions after Success.initrd dt &&
      covers (Reloc.Args.data img dt) Success.initrd path.initrd.shelf p) &&
    Success.holds path.initrd.shelf Success.initrd p after.cells false &&
    path.initrd.accepts path.span Success.initrd p mask img dt &&
    decide (path.initrd.returns p)

theorem trace {k : Nat}
    (prescan : Padding.Pads dt mask (Fdt.word dt 8) k)
    (tag : SkipTail.Word dt mask k 1)
    (name : SkipReturn.Label dt mask k (Opening.limit dt) [])
    (room : k+12 ≤ Opening.limit dt) (inside : Opening.limit dt ≤ dt.size)
    (small : dt.size < 2^32)
    (pads : Padding.Pads dt mask (k+8) fieldsAt)
    (fields : Fields dt mask (Opening.limit dt) fieldsAt first)
    (left : Fits Success.arguments img dt (Opening.limit dt))
    (right : Fits Success.initrd img dt (Opening.limit dt))
    (argsSpace : Space (Reloc.Args.data img dt) Success.arguments)
    (initrdSpace : Space (Reloc.Args.data img dt) Success.initrd)
    (origin : ∃ n t total before,
      Family.advance mask (Reloc.Args.data img dt) (Reloc.Args.start dt) n = some t ∧
      t.pc = Padding.enter ∧ Padding.Entry t.model Success.arguments (k+8) (Opening.limit dt) total before ∧
      Available path.args.shelf Success.arguments p t.model.cells)
    (args : Prefix Success.arguments img dt mask (Opening.limit dt) first j)
    (initrd : Prefix Success.initrd img dt mask (Opening.limit dt) first j)
    (code : checked path Success.arguments Success.initrd = true)
    (accept : accepts path p mask img dt j = true) :
    ∃ n, Family.Trace mask (Reloc.Args.data img dt) Reloc.Args.Final (Reloc.Args.start dt) n := by
  simp only [checked,Success.MatchPath.checked,Bool.and_eq_true] at code
  obtain ⟨⟨⟨firstCode,secondCode⟩,clearFirst⟩,clearSecond⟩ := code
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at accept
  obtain ⟨⟨⟨⟨⟨⟨ptr,ptr'⟩,observe⟩,resume⟩,stored'⟩,observe'⟩,exit⟩ := accept
  obtain ⟨_,_,_,_,lead,pc,live,stored⟩ := origin
  obtain ⟨_,_,entry,firstSaved⟩ :=
    fields.resume pads left argsSpace args lead pc live clearFirst stored
  obtain ⟨_,_,_,_,middle,pc',again,kept⟩ := afterFirst resume.1.2 entry firstCode ptr firstSaved observe
    resume.1.1 stored' resume.2 prescan tag name room inside small
  obtain ⟨_,_,chosen,lastSaved⟩ :=
    fields.resume pads right initrdSpace initrd middle pc' again clearSecond kept
  exact ⟨_,Success.Stage.verify secondCode chosen ptr' lastSaved observe' exit⟩

end Retry

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
