import M0.Code.Advance
import M0.Runtime.Geometry.Selection.Calls
import M0.Runtime.Geometry.Compact.Link

/-! Execute independent examples outside the boot producer's six-row shape. -/
namespace Tests.M0.Selection
open MachCSL _root_.M0 _root_.M0.Bare _root_.M0.Early _root_.M0.Regions.Normalize
open _root_.M0.Runtime.Geometry.Selection

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

private def dirty : Bytes := fun _ => 0xa5
private def select (rs : List Region) (expect : Winners) : Bool :=
  let table := Allocator.seedFor rs dirty
  let s := entryState (fun _ => 0) dirty dirty table
  let path := (pre ++ trace vacant rs) ++ (finish expect.hasHigh).flatten
  (Early.observe Allocator.checkPC s path Allocator.retPC (inspectFor expect)).isSome

-- The reserved area is larger than either of the two usable low ranges.
-- A tie below and a tie above 4 GiB must both preserve the earlier choice.
private def mixed := [span 0x2000 0x5000 8, span 0x8000 0x18000 4,
  span 0xffffd000 0x100002000 8, span 0x100004000 0x100006000 8]

example : select mixed ⟨0x2000,0x5000,0x100000000,0x100002000⟩ = true := by kernel_rfl
example : select [span 0x2000 0x3000 4] ⟨0,0,0,0⟩ = true := by kernel_rfl
example : select [span 0x100000000 0x100007000 8] ⟨0,0,0x100000000,0x100007000⟩ = true := by
  kernel_rfl

section Calls
open _root_.M0.Runtime _root_.M0.Runtime.Allocation _root_.M0.FrameMeta

private def bank : RamBank := ⟨0x1000,0x100010000⟩
private def bytes := Allocator.seedFor mixed dirty

private theorem backing : Backed mixed bank := by
  constructor
  · constructor
    · simp only [mixed,List.forall_mem_cons]
      unfold Extrema.validEntry
      decide +kernel
    · simp only [mixed,List.pairwise_cons,List.forall_mem_cons]
      decide +kernel
  · simp only [mixed,List.forall_mem_cons]
    decide +kernel
  exact ⟨_,List.mem_cons_self,rfl,by decide⟩

private theorem encoded : encodes (slice bytes 0x38) mixed := by
  refine ⟨by kernel_rfl,?_⟩
  intro i hi
  change i < 4 at hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

-- Exact low fit, failed oversize request, two high pages and final failure.
-- No descriptor bytes or cursor positions are assumed between the calls.
private def requests := [0x3000,0x3000,0x1000,0x1000,0x1000]
private def expected : List Pools.Cursors.Event :=
  [⟨some 0x2000,0x3000⟩,⟨none,0x3000⟩,⟨some 0x100000000,0x1000⟩,
    ⟨some 0x100001000,0x1000⟩,⟨none,0x1000⟩]

example :
    let s := vacant.select mixed
    ∃ t out k, Early.run Allocator.checkPC (entryState (fun _ => 0) dirty dirty bytes)
      ((pre ++ trace vacant mixed) ++ (finish true).flatten) bank = some (Allocator.retPC,t) ∧
      Batch.Calls backing.arena (caller t KA.frameMeta) s.cursors expected out
        ⟨⟨0x5000,0x5000⟩,⟨0x100002000,0x100002000⟩⟩ k := by
  have bounded : ∀ n ∈ requests, Batch.Bounded n := by
    simp only [requests,List.forall_mem_cons]
    unfold Batch.Bounded Pools.Cursors.Pages
    decide
  obtain ⟨t,exec,_,calls⟩ := backing.initialize (by decide) ⟨by decide,by decide⟩
    (by decide) (fun _ => 0) dirty dirty bytes encoded KA.frameMeta requests bounded
  obtain ⟨out,k,path,_⟩ := calls.returned
  exact ⟨t,out,k,exec,path⟩

end Calls

section Emit
open _root_.M0.Runtime.Geometry.Normalize

private def attempt (n : Nat) (ops : List Site) :=
  let r := regsFor 3 (fun _ => 0) (word n) 0x2000 0x7000
  Early.run emit ⟨(r.set 7 0x108).set 29 0x7000,Merge.work (count dirty n) dirty⟩ ops

-- Last legal slot, byte-sized tag store, untouched padding and predecessor.
private def full : Bool :=
  match attempt 511 push with
  | some (pc,⟨_,a :: _⟩) =>
    pc == (rv_next% base [260]) && read a.bytes 0x3000 8 == 512 &&
      read a.bytes 0x2fe8 8 == 0x2000 && read a.bytes 0x2ff0 8 == 0x5000 &&
      a.bytes 0x2fe7 == 0xa5 && read a.bytes 0x2ff8 8 == 0xa5a5a5a5a5a5a508
  | _ => false

example : full = true := by kernel_rfl
-- The first out-of-range slot branches away before the first store.
example : (attempt 512 Merge.normalizeRegions_at246).map Prod.fst = some (rv_next% base [319]) := by kernel_rfl

-- At compaction, preceding merges may leave the output cursor many rows
-- behind the input. A different tag must bypass the size addition.
private def combine (tag : BitVec 8) (last : Addr) : Option (Addr × Addr) :=
  let left := (span 0x3000 0x5000 8).put dirty 48
  let xs := (span 0x5000 0xb000 tag).put left (510 * 24)
  let init : RegMap := fun _ => 0
  let r := (((init.set 11 (tmp+72)).set 14 (tmp+0x2fe0)).set 10 510).set 28 last
  let r := (r.set 13 3).set 17 511
  let ops := Compact.compareSites ++ (if tag == 8 then Compact.equalSites else Compact.moveSites)
  match Early.run Compact.comparePC ⟨r,Merge.work xs dirty⟩ ops with
  | some (pc,⟨_,s :: _⟩) => some (pc,read s.bytes (if tag == 8 then 56 else 80) 8)
  | _ => none

example : combine 8 510 = some ((rv_next% base [299]),0x8000) := by kernel_rfl
example : combine 8 511 = some ((rv_next% base [278]),0x8000) := by kernel_rfl
example : combine 4 510 = some ((rv_next% base [299]),0x6000) := by kernel_rfl
example : combine 4 511 = some ((rv_next% base [278]),0x6000) := by kernel_rfl

-- Directly execute the whole pass, comparing with independent expected
-- rows. Include both self-copy and downward moves before the last merge.
private def checkPass (input expected : List Region) : Bool :=
  let xs := emitAll 0 (count dirty 0) input
  let r := (Compact.startRegs (fun _ => 0) input.length).set 28 (word (input.length-1))
  match Early.run exit ⟨r,Merge.work xs dirty⟩ (Compact.sites input) with
  | some (pc,⟨q,[a,d]⟩) =>
    pc == Copy.entry && Merge.check q && Merge.contents a.bytes expected &&
      d.bytes 0 == 0xa5 && a.bytes 0x2fff == 0xa5
  | _ => false

example : checkPass [] [] = true := by kernel_rfl
example : checkPass [span 0 4096 8] [span 0 4096 8] = true := by kernel_rfl
example : checkPass
    [span 0 0x1000 1,span 0x1000 0x2000 8,span 0x2000 0x3000 8,span 0x3000 0x5000 8,
     span 0x5000 0x7000 4,span 0x7000 0x9000 8,span 0x9000 0xa000 8]
    [span 0 0x1000 1,span 0x1000 0x5000 8,span 0x5000 0x7000 4,span 0x7000 0xa000 8] = true := by
  kernel_rfl

example : (Early.run exit ⟨Compact.startRegs (fun _ => 0) 513,[]⟩ Merge.normalizeRegions_at260).map Prod.fst =
    some Compact.invalid := by kernel_rfl

end Emit
end Tests.M0.Selection
