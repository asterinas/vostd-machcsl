import M0.Runtime.Reloc.Family.Processors
import M0.Runtime.Reloc.Launch

/-! Keep only the ISA probe per status variant. The main execution
certificate is shared, and the target's enabled count is an output of
file checks independent of the source count. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Probe.Entry (img : Image) where
  file : File
  proof : Probe img file

variable {img : Image} {src dt : File} {n target : Nat}

def Probe.Entry.covers (dt : File) (p : Probe.Entry img) : Bool :=
  agrees (probeMask p.file) p.file dt

private def choose (dt : File) : (ps : List (Probe.Entry img)) →
    ps.any (Probe.Entry.covers dt) = true → {p : Probe.Entry img // p.covers dt = true}
  | [], h => nomatch h
  | p :: ps, h =>
    if ok : p.covers dt = true then ⟨p,ok⟩ else
      choose dt ps ((Bool.or_eq_true_iff.mp h).resolve_left ok)

namespace Certificate

def probes (c : Certificate img src n) (extra : List (Probe.Entry img)) :=
  ⟨src,c.original⟩ :: extra

def supported (c : Certificate img src n) (extra : List (Probe.Entry img))
    (dt : File) (target : Nat) : Bool :=
  c.accepts dt target && (c.probes extra).any (Probe.Entry.covers dt)

def reuseAny (c : Certificate img src n) (extra : List (Probe.Entry img))
    (ok : c.supported extra dt target = true) : Reloc.Certificate img dt target :=
  let p := choose dt (c.probes extra) (Bool.and_eq_true_iff.mp ok).2
  c.reuseWith p.val.proof (Bool.and_eq_true_iff.mp ok).1 p.property

end Certificate

end M0.Runtime.Reloc.Family
