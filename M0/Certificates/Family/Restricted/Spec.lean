import M0.Certificates.Family.Uniform

/-! A CPU with an unsupported extension string may stay disabled.
A source marked "okay" needs proofs for both outcomes. A source
marked "fail" only needs the disabled arm, and the target must keep it
disabled. The unrestricted template contract remains unchanged. -/

namespace M0.Runtime.Reloc.Family.Restricted
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Feature

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

/-- Keep all immutable bytes and status encodings checked by the
ordinary template. A target may reduce the set of active slots. -/
def accepts (src dt : File) : Bool :=
  Raw.compatible src dt &&
    (Feature.Canonical.offsets src).all fun i => !Raw.on dt i || Raw.on src i

/-- At the machine level choices are determined by all five bytes. -/
def Subset (src dt : File) (rs : List Round) : Prop :=
  ∀ r ∈ rs, r.enabled src dt = true → r.enabled src src = true

/-- Reuse the original induction for any unrestricted suffix. A skipped
slot still requires an actual instruction trace and the common output
state, including the frame of the running intersection. -/
inductive Prefix (img : Image) (src : File) : Cut → List Round → Prop where
  | suffix {c rs} (rest : Loop img src c rs) : Prefix img src c rs
  | step {c r rs} (arm : Round.valid img src c r) (rest : Prefix img src r.out rs) :
      Prefix img src c (r :: rs)
  | skip {c r rs} (inactive : r.enabled src src = false) (hdr : 40 ≤ r.pos)
      (arm : checked (branchMask src r.pos) (framed img (paint src r.pos false))
        (fun t => covers t r.out = true) c r.skip)
      (rest : Prefix img src r.out rs) : Prefix img src c (r :: rs)

def Valid (img : Image) (src : File) (p : Plan) : Prop :=
  checked (scanMask src) (data img src) (fun t => covers t (invariant p.entry false) = true)
    Feature.start p.before ∧ Prefix img src p.entry p.rounds

/-- Public interface. The code proof and traversal witnesses remain in
the source profile. An edited file is checked solely by `accepts`. -/
def Profile (img : Image) (src : File) : Prop :=
  ∀ {dt : File}, accepts src dt = true → Certifies img dt

end M0.Runtime.Reloc.Family.Restricted
