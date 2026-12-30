import M0.Runtime.Format.Progress
import M0.Runtime.Metadata.Borrow.Captured.SpareBoot
import M0.Runtime.Metadata.Borrow.Traversal.Spec

/-! Recover the empty entries traversed in the three bootstrap tables.
The last L2 and L3 entries are read separately at the end of each frame.
Entries used for translation stay in the shared mapping. -/
namespace M0.Runtime.Input
open MachCSL M0.Early M0.Mapped Iris Iris.BI Iris.ProofMode Metadata
open Metadata.Borrow.Skip (base rootClear secondBase secondCount clearRange)
open Rust.PostFdt (words)
open Metadata.Borrow.Walk (childCount)

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

private inductive Gap where
  | run (a : PAddr) (n : Nat)
  | last (a : PAddr)

private def Gap.addr : Gap → PAddr
  | .run a _ | .last a => a

private def Gap.count : Gap → Nat
  | .run _ n => n
  | .last _ => 1

private def Gap.remove (pool : FreeRAM) (g : Gap) :=
  pool.takeRange g.addr (8*g.count)

private def Gap.clear (img : Image) (g : Gap) :=
  clearRange img g.addr g.count

private def children : List Gap :=
  [.run KA.bootL3 childCount, .run KA.bootL2 1, .run (KA.bootL2+16) 509,
   .last (KA.bootL2+0xff8), .last (KA.bootL3+0xff8)]

private def gaps : List Gap :=
  .run base Borrow.Skip.count :: .run secondBase secondCount :: children

def tablesClear (img : Image) := rootClear img && children.all (Gap.clear img)

private theorem gapBounds : ∀ g ∈ gaps, g.addr.toNat + 8*g.count ≤ Bss.startPA.toNat + Bss.size ∧
      tailStatic.allows g.addr (8*g.count) = true ∧
      avoids (pcs Format.Console.program.rows) 4 g.addr (8*g.count) = true ∧
      g.addr.toNat + 8*g.count ≤ Tail.apPA.toNat := by decide +kernel

private theorem retainAbove (addr : Nat) (lo : Tail.apPA.toNat ≤ addr)
    (pool : FreeRAM) (prior : pool.free addr) (xs : List Gap) (included : xs ⊆ gaps) :
    (xs.foldl Gap.remove pool).free addr := by
  induction xs generalizing pool with
  | nil => exact prior
  | cons g xs ih =>
    have before := (gapBounds g (included List.mem_cons_self)).2.2.2
    exact ih (Gap.remove pool g) ⟨prior,Or.inr (Nat.le_trans before lo)⟩
      (fun _ mem => included (List.mem_cons_of_mem g mem))

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

private theorem tableGapFree {img : Image} (geo : Geometry.Suitable i.config)
    (code : Parser img) (fits : img.fits i.config = true) (g : Gap) (hg : g ∈ gaps) :
    available i.descriptorPool.free g.addr (8*g.count) := by
  obtain ⟨low,ok,unused,before⟩ := gapBounds g hg
  have free := i.tailPool.sound (i.tailKeeps code fits _ _ low ok)
  exact (free.after_rows unused).after_range
    (.inr (Nat.le_trans before (Descriptor.above (i.plan geo))))

theorem suffixFree {img : Image} (geo : Geometry.Suitable i.config)
    (code : Parser img) (fits : img.fits i.config = true) :
    available i.descriptorPool.free secondBase (8*secondCount) :=
  i.tableGapFree geo code fits (.run secondBase secondCount) (List.mem_of_getElem? (i := 1) rfl)

/-- Remaining physical memory after the walker takes the seven disjoint
intervals. No ownership is removed on the blocked descriptor branch. -/
def scanRAM : FreeRAM := gaps.foldl Gap.remove i.descriptorPool

/-- The root and the two boot tables lie below every later allocation. -/
theorem scanCursors {img : Image} (geo : Geometry.Suitable i.config)
    (code : ProgramCode img Format.Console.program) :
    (Pools.Cursors.afterMetadata i.config).Valid i.scanRAM machine.ram :=
  (i.afterValidFor geo code).keepAbove (i.remainingAbove geo)
    (fun addr lo prior => retainAbove addr lo i.descriptorPool prior gaps (List.Subset.refl _))

theorem scanSpare {img : Image} (geo : Geometry.Suitable i.config)
    (code : ProgramCode img Format.Console.program) :
    Borrow.Captured.Spare i.config (Pools.Cursors.afterMetadata i.config) i.scanRAM :=
  (i.descriptorSpare geo code).keep fun p lo free =>
    retainAbove p (Nat.le_trans (i.remainingAbove geo) lo) i.descriptorPool free gaps (List.Subset.refl _)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private def Gap.own : Gap → IProp GF
  | .run a n => words a n Borrow.Skip.empty
  | .last a => bytesPointsTo a 8 (DFrac.own 1) 0

def scanPool (real : BootImage) : IProp GF :=
  if Descriptor.covered i.config then
    iprop(Borrow.Traversal.ranges ∗ bytesPointsTo (KA.bootL3+0xff8) 8 (DFrac.own 1) 0 ∗
      real.pool i.scanRAM.free)
  else real.pool i.descriptorPool.free

private theorem claimEmpty {img : Image} {real : BootImage} {g : Gap}
    (pool : FreeRAM) (loaded : img.Loaded real) (clear : g.clear img = true)
    (free : available pool.free g.addr (8*g.count)) (ram : inRam g.addr (8*g.count)) :
    real.pool pool.free ⊢@{IProp GF} g.own ∗ real.pool (Gap.remove pool g).free := by
  obtain ⟨layout,zeros⟩ := Bool.and_eq_true_iff.mp clear
  have own := real.pool_bytes (GF := GF) (keep := (Gap.remove pool g).free)
    curCtx g.addr (fun _ => 0) (8*g.count) ram (by
      intro j hj
      rw [(BootImage.ram_offset ram j hj).2,loaded.data layout _ (by omega) (by omega)]
      exact eq_of_beq (List.all_eq_true.mp zeros j (List.mem_range.mpr hj)))
    free (fun _ h => h)
  refine own.trans (sep_mono ?_ .rfl)
  cases g with
  | run a n => exact zero_words a n
  | last a => exact zero_word a 8

private theorem claimAll {img : Image} {real : BootImage} (pool : FreeRAM)
    (loaded : img.Loaded real) (xs : List Gap)
    (clear : xs.all (Gap.clear img) = true)
    (free : ∀ g ∈ xs, available pool.free g.addr (8*g.count))
    (ram : ∀ g ∈ xs, inRam g.addr (8*g.count))
    (sep : xs.Pairwise (fun a b => apart a.addr (8*a.count) b.addr (8*b.count))) :
    real.pool pool.free ⊢@{IProp GF}
      xs.foldr (fun g rest => iprop(g.own ∗ rest)) (real.pool (xs.foldl Gap.remove pool).free) := by
  induction xs generalizing pool with
  | nil => exact .rfl
  | cons g xs ih =>
    obtain ⟨first,others⟩ := Bool.and_eq_true_iff.mp (List.all_cons .. ▸ clear)
    obtain ⟨away,tail⟩ := List.pairwise_cons.mp sep
    have head := claimEmpty (GF := GF) pool loaded first (free g List.mem_cons_self)
      (ram g List.mem_cons_self)
    have rest := ih (Gap.remove pool g) others
      (fun x hx => (free x (List.mem_cons_of_mem _ hx)).after_range (away x hx))
      (fun x hx => ram x (List.mem_cons_of_mem _ hx)) tail
    exact head.trans (sep_mono .rfl rest)

theorem rootEntries [BootWindow] {img : Image} {real : BootImage}
    (geo : Geometry.Suitable i.config) (code : Parser img) (fits : img.fits i.config = true)
    (loaded : img.Loaded real) (clear : tablesClear img = true) :
    real.pool i.descriptorPool.free ⊢@{IProp GF} i.scanPool real := by
  unfold scanPool
  split
  · have checked : gaps.all (Gap.clear img) = true := by
      simpa only [gaps,tablesClear,rootClear,List.all_cons,Gap.clear,Gap.addr,Gap.count,
        Bool.and_assoc] using clear
    have inside : ∀ g ∈ gaps, kernelWindow.contains g.addr (8*g.count) := by decide +kernel
    have claim := claimAll (GF := GF) i.descriptorPool loaded gaps checked
      (i.tableGapFree geo code fits) (fun g hg => BootWindow.ram (inside g hg)) (by decide +kernel)
    unfold Borrow.Traversal.ranges scanRAM
    simp only [gaps,children,List.foldr_cons,List.foldr_nil,Gap.own] at claim ⊢
    iintro Hpool
    icases claim $$ Hpool with ⟨Hfirst,Hsecond,Hchild,Hhead,Htail,Hlast,Hend,Hfree⟩
    iframe Hfirst Hsecond Hchild Hhead Htail Hlast Hend Hfree
  exact .rfl

end M0.Runtime.Input
