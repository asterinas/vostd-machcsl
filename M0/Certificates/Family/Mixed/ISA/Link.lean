import M0.Certificates.Family.Mixed.ISA.Proof
import M0.Certificates.Family.Mixed.Intersection.Link
import M0.Certificates.Checks.ISA.Apply

/-! The plan stores one checked scan per distinct observation sequence.
Each use names a caller-specific return state and claims an execution
length. Both are checked at the call site. -/
namespace M0.Runtime.Reloc.Feature.Mixed
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Family Family.Queries
open Pattern Pattern.ISA

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

structure ScanRef where
  index : Nat
  count : Nat
  out : Cut

def ScanRef.check (book : List Scan) (img : Image) (src : File) (h : Mask)
    (c : Cut) (r : ScanRef) : Bool :=
  book[r.index]?.any fun s =>
    s.count == r.count && (s.applyAt img src h c).any (fun q => ISA.same q r.out)

/-- The ordinary branch proof can end after the complete ISA scan,
or just before a shared proof that executes its final part. -/
structure Choice extends Round where
  scan : Option ScanRef
  cpu : Masks
  width : StatusWidth

def Choice.enabled (src dt : File) (r : Choice) := hit src dt r.pos true r.width

def Choice.supports (src dt : File) (r : Choice) :=
  r.enabled src dt || hit src dt r.pos false r.width

def Choice.blocks (src dt : File) (r : Choice) : Nat :=
  if r.enabled src dt then length r.probe + (r.scan.map ScanRef.count).getD 0 + 4 + length r.back
  else length r.skip

def Choice.check (book : List Scan) (img : Image) (src : File) (c : Cut) (r : Choice)
    (post : Cut → Prop) : Prop :=
  r.checkVia img src c (fun t =>
    let q := (r.scan.map ScanRef.out).getD t
    r.scan.all (ScanRef.check book img (paint src r.pos true r.width) (branchMask src r.pos r.width) t) = true ∧
      Intersection.Valid img src q r.resume r.cpu) post r.width

def Choice.next (src dt : File) (ms : Masks) (r : Choice) :=
  if r.enabled src dt then r.cpu.meet ms else ms

variable {book : List Scan} {img : Image} {src dt : File} {h : Mask} {c : Cut}

theorem ScanRef.path {r : ScanRef} (code : book.all Scan.checked = true)
    (fixed : Agreement h src dt) (ok : r.check book img src h c = true) :
    Feature.Path (framed img dt) c r.out r.count := by
  unfold check at ok
  cases find : book[r.index]? with
  | none => rw [find] at ok; contradiction
  | some s =>
    rw [find,Option.any_some,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨n,ok⟩ := ok
    cases run : s.applyAt img src h c with
    | none => rw [run] at ok; contradiction
    | some q =>
      rw [run,Option.any_some] at ok
      rw [← ISA.same_eq ok,← n]
      exact Scan.path fixed (List.all_eq_true.mp code s (List.mem_of_getElem? find)) run

theorem Choice.execute {r : Choice} {post : Cut → Prop}
    (code : book.all Scan.checked = true) (a : Agreement (scanMask src) src dt)
    (ms : Masks) (ok : r.check book img src c post) (allowed : r.supports src dt = true) :
    ∃ q, Feature.Path (data img dt) (masked c ms) (masked q (r.next src dt ms))
      (r.blocks src dt) ∧ post q := by
  apply Round.executeVia (width := r.width) (n := (r.scan.map ScanRef.count).getD 0) a ms (r.cpu.meet ms) ok allowed
  intro t result fixed
  obtain ⟨check,intersection⟩ := result
  cases hs : r.scan with
  | none =>
    simp only [hs,Option.map_none,Option.getD_none] at intersection
    exact intersection.path a ms
  | some ref =>
    simp only [hs,Option.all_some,Option.map_some,Option.getD_some] at check intersection
    exact Feature.Path.trans (preserveMasks (ScanRef.path code fixed check) ms)
      (intersection.path a ms)

end M0.Runtime.Reloc.Feature.Mixed
