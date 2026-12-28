import M0.Certificates.Family.Uniform

/-! Mixed CPU trees may contain disabled slots with usable ISA probes
and slots that cannot participate in the same extension intersection.
The ordinary template contract and the default restriction are unchanged. -/

namespace M0.Runtime.Reloc.Family.Restricted
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Feature

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

/-- Accept source-enabled slots and any additional status offsets whose
enabled and disabled arms have both been proved. By default a previously
disabled slot stays off. -/
def accepts (src dt : File) (extra : List Nat := []) : Bool :=
  Raw.compatible src dt &&
    (Feature.Canonical.offsets src).all fun i => !Raw.on dt i || Raw.on src i || extra.contains i

/-- At the machine level choices are determined by all five bytes. -/
def Subset (src dt : File) (rs : List Round) (extra : List Nat := []) : Prop :=
  ∀ r ∈ rs, r.enabled src dt = true → r.enabled src src = true ∨ r.pos ∈ extra

/-- Reuse the original induction for any unrestricted suffix. A skipped
slot still requires an actual instruction trace and the common output
state, including the frame of the running intersection. -/
inductive Prefix (img : Image) (src : File) (extra : List Nat) : Cut → List Round → Prop where
  | suffix {c rs} (rest : Loop img src c rs) : Prefix img src extra c rs
  | step {c r rs} (arm : Round.valid img src c r) (rest : Prefix img src extra r.out rs) :
      Prefix img src extra c (r :: rs)
  | skip {c r rs} (inactive : r.enabled src src = false) (locked : r.pos ∉ extra)
      (hdr : 40 ≤ r.pos)
      (arm : checked (branchMask src r.pos) (framed img (paint src r.pos false))
        (fun t => covers t r.out = true) c r.skip)
      (rest : Prefix img src extra r.out rs) : Prefix img src extra c (r :: rs)

def Valid (img : Image) (src : File) (p : Plan) (extra : List Nat := []) : Prop :=
  checked (scanMask src) (data img src) (fun t => covers t (invariant p.entry false) = true)
    Feature.start p.before ∧ Prefix img src extra p.entry p.rounds

/-- Public interface. The code proof and traversal witnesses remain in
the source profile. An edited file is checked solely by `accepts`. -/
def Profile (img : Image) (src : File) (extra : List Nat := []) : Prop :=
  ∀ {dt : File}, accepts src dt extra = true → Certifies img dt

end M0.Runtime.Reloc.Family.Restricted
