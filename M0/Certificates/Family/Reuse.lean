import M0.Certificates.Family.Canonical
import M0.Certificates.Family.LoopLaunch

/-! All three forms of ISA evidence justify the original run. Only the
two plans that check both status branches support new CPU selections. -/
namespace M0.Runtime.Reloc.Feature
open MachCSL Family

inductive Evidence where
  | derived
  | shared (plan : Plan)
  | trace (parts : Pieces)

def Evidence.count (src : File) : Evidence → Nat
  | .derived => Canonical.blocks src src (Canonical.offsets src)
  | .shared p => p.blocks src src
  | .trace parts => length parts

def Evidence.Valid (img : Image) (src : File) : Evidence → Prop
  | .derived => Canonical.accepts img src (Canonical.offsets src) = true ∧
      (Canonical.layout src).stable src = true
  | .shared p => p.valid img src ∧ p.stable src = true
  | .trace parts => Family.checked (Family.probeMask src) (data img src) Final start parts

theorem Evidence.sound {img : Image} {src : File} {e : Evidence} (ok : e.Valid img src) :
    Family.FeatureProof img src (e.count src) := by
  cases e with
  | derived =>
    rw [Evidence.Valid] at ok
    rw [Evidence.count,Canonical.blocks_eq]
    exact Plan.evidence (Canonical.sound ok.1) ok.2
  | shared p =>
    rw [Evidence.Valid] at ok
    exact Plan.evidence ok.1 ok.2
  | trace parts =>
    exact Family.FeatureProof.ofTrace ⟨parts,rfl,ok⟩

def Evidence.loop? {img : Image} {src : File} :
    (e : Feature.Evidence) → e.Valid img src → Option (LoopProof img src)
  | .derived, ok => some ⟨Feature.Canonical.layout src,Feature.Canonical.sound ok.1⟩
  | .shared p, ok => some ⟨p,ok.1⟩
  | .trace _, _ => none

end M0.Runtime.Reloc.Feature
