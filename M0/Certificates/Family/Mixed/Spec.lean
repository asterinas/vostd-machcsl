import M0.Certificates.Family.ProbeProof
import M0.Certificates.Family.Mixed.ISA.Link

/-! A CPU sequence may interleave editable `okay` and `ok` properties with
fixed encodings, including an absent status. Each editable slot provides
the ordinary pair of checked ISA branches. A fixed span preserves the
running intersection until an actual counter update is reached. -/
namespace M0.Runtime.Reloc.Feature.Mixed
open MachCSL Family

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

inductive Step where
  | span (parts : Pieces) (out : Cut)
  | intersect (resume : Cut) (cpu : Masks)
  | scan (ref : ScanRef)
  | choice (arm : Choice)

def Step.out : Step → Cut
  | .span _ q | .intersect q _ => q
  | .scan ref => ref.out
  | .choice r => r.out

def Step.enabled (src dt : File) : Step → Bool
  | .span .. | .scan .. => false
  | .intersect .. => true
  | .choice r => r.enabled src dt

def Step.next (src dt : File) (ms : Masks) : Step → Masks
  | .span .. | .scan .. => ms
  | .intersect _ cpu => cpu.meet ms
  | .choice r => r.next src dt ms

def Step.allowed (src dt : File) : Step → Bool
  | .choice r => r.supports src dt
  | _ => true

def Step.blocks (src dt : File) : Step → Nat
  | .span xs _ => length xs
  | .intersect .. => 4
  | .scan ref => ref.count
  | .choice r => r.blocks src dt

def Step.clear (src : File) : Step → Bool
  | .choice r => decide (r.pos + r.width.size ≤ src.size ∧ (probeMask src).outside r.pos r.width.size)
  | _ => true

/-- The fixed paths may read every status except the editable slots.
RAM, hart IDs, timebase and other mutable fields stay protected. -/
def mask (src : File) (xs : List Step) : Mask :=
  {probeMask src with fields := (probeMask src).fields ++ xs.filterMap fun
    | .choice r => some ⟨r.pos,r.width.size⟩
    | _ => none}

def Step.check (book : List Scan) (img : Image) (src : File) (h : Mask) (c : Cut) : Step → Prop
  | .span xs q => checked h (framed img src) (fun t => covers t q = true) c xs
  | .intersect q cpu => Intersection.Valid img src c q cpu
  | .scan ref => ref.check book img src h c = true
  | .choice r => r.check book img src c (fun t => covers t r.out = true)

def Returned (c : Cut) : Prop :=
  c.pc = stop ∧ c.model.regs.get 2 = .lit KernelInit.frameSP ∧ c.model.regs.get 3 = .reg 3

instance (c : Cut) : Decidable (Returned c) := by unfold Returned; infer_instance

inductive Sequence (book : List Scan) (img : Image) (src : File) (h : Mask) : Cut → List Step → Prop where
  | done {c} (post : Returned c) : Sequence book img src h c []
  | more {c x xs} (head : Step.check book img src h c x) (tail : Sequence book img src h x.out xs) :
      Sequence book img src h c (x :: xs)
  | last {c r} (head : Choice.check book img src c r Returned) :
      Sequence book img src h c [.choice r]

structure Script where
  book : List Scan
  before : Pieces
  entry : Cut
  steps : List Step

def Script.valid (img : Image) (src : File) (p : Script) : Prop :=
  p.book.all Scan.checked = true ∧
  checked (scanMask src) (data img src) (fun t => covers t (invariant p.entry false) = true)
    Feature.start p.before ∧ Sequence p.book img src (mask src p.steps) p.entry p.steps

def Script.supports (src dt : File) (p : Script) : Bool :=
  p.steps.all (Step.allowed src dt) && p.steps.any (Step.enabled src dt)

def Script.stable (src : File) (p : Script) : Bool :=
  p.supports src src && p.steps.all (Step.clear src)

def Script.blocks (src dt : File) (p : Script) : Nat :=
  length p.before + (p.steps.map (Step.blocks src dt)).sum

/-- Compute the intersection for the target's status bytes. The
transition at each enabled slot is justified for all previous words. -/
def Script.result (src dt : File) (p : Script) : Masks :=
  p.steps.foldl (Step.next src dt) .initial

end M0.Runtime.Reloc.Feature.Mixed
