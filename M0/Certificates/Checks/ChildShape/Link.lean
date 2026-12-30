import M0.Certificates.Checks.ChildShape.Proof

/-! Reuse the checked body at either calling site in processorCount. -/
namespace M0.Runtime.Reloc.Pattern.ChildShape
open MachCSL Family

def candidate (x : ChildShape) (s : Child.Step) : Child.Step :=
  {s with stop := s.pos + x.span, blocks := x.blocks}

def matchStep (x : ChildShape) (img : Image) (dt : File) (first : Bool) (s : Child.Step) :=
  x.fits img dt (Child.counting first) (x.candidate s)

theorem counting {img : Image} {dt : File} {first : Bool} {s : Child.Step} {x : ChildShape}
    (code : x.checked (Child.counting false) = true)
    (ok : x.fits img dt (Child.counting first) s = true) :
    Family.child img dt (Child.counting first) s = true :=
  instantiate (f := Child.counting first) code ok

end M0.Runtime.Reloc.Pattern.ChildShape
