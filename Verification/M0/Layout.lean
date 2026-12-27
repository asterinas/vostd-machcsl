import Verification.M0.Search
import M0.Safety.Universal

/-! Launch the same linked ELF on an independently supplied layout.
The input checks use symbolic pieces, the parsed tree and observed bytes.
No list of reference files or target execution is needed. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc
open Family.FromFile
open M0.Artifact (image code)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- Nonempty CPU and core lists, header and property reads, the two ISA
branches for each CPU, cursor joins and file metadata for the counter. -/
def LayoutFits (dt : File) : Prop :=
  argsFit dt = true ∧
  Pattern.Discovery.fits image dt = true ∧
  (Reserve.off dt).toNat < dt.size ∧
  reserveFit dt = true ∧
  initrdFit dt = true ∧
  Feature.Canonical.accepts image dt (Feature.Canonical.offsets dt) = true ∧
  (Feature.Canonical.layout dt).stable dt = true ∧
  Pattern.Search.fits image dt (route dt).children.parent (route dt).children.start
    (route dt).lookupBlocks = true ∧
  Pattern.covered image dt (route dt).children.items true = true ∧
  Family.metadata image dt (route dt).children (harts dt) = true

instance (dt : File) : Decidable (LayoutFits dt) := by
  unfold LayoutFits
  infer_instance

theorem LayoutFits.ready {dt : File} (ok : LayoutFits dt) : Ready image dt := by
  obtain ⟨a,m,r,t,i,isa,stable,c,w,fields⟩ := ok
  exact ⟨arguments_ok a,Bool.or_eq_true_iff.mpr (.inl m),r,reservations_ok t,initramfs_ok i,
    by kernel_rfl,isa,stable,Bool.or_eq_true_iff.mpr (.inl c),w,fields⟩

section
variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem boot_of_layout (dt : File) (pa : PAddr) (fw hid : Nat)
    (ok : LayoutFits dt) (fits : LaunchConditions machine image dt pa fw hid) :
    SupervisorSafety (GF := GF) image dt pa fw hid :=
  ok.ready.supervisor code.onBoard (LaunchConditions.iff.mp fits)

theorem reset_of_layout (dt : File) (fw : Nat) (a : Reset.Args)
    (ok : LayoutFits dt) (fits : ResetConditions machine image dt fw a) :
    ResetSafety (GF := GF) image dt fw a :=
  ok.ready.reset code.onBoard (ResetConditions.iff.mp fits)

end
end M0.FileChecks
