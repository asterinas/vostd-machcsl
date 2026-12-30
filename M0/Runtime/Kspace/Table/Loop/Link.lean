import M0.Runtime.Kspace.Table.Loop.Proof

/-! Specializations for a cleared root after a prefix of successful
allocations. The next slot remains zero. Revisiting an installed
pointer provably triggers the failed unwrap. -/
namespace M0.Runtime.Kspace.Table.Loop
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {img : Image} {root child : PAddr} {s u t : State}
    {f : Bytes} {d i j : Nat} {l : BitVec 8}
variable {xs : List PAddr}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem fresh (h : Point b s root d (i + xs.length) l) (hi : i + xs.length < 512)
    (inner : l ≠ 1) (ro : ReadOnly img s.mem) (elf : Next.ImageOK img) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Enter.loopPC
      iprop(s.own cpu ∗ block root 4096 (fill (fun _ => 0) i xs)) requestRows Next.allocator
      iprop(t.own cpu ∗ block root 4096 (fill (fun _ => 0) i xs)) ∧
      Requested b s t root d (i + xs.length) (fill (fun _ => 0) i xs) l := by
  apply request cpu hc image p cov ram h hi inner _ ro elf
  rw [untouched (.inr (Nat.le_refl _))]
  rfl

theorem revisit (h : Point b s root d (i+j) l) (hi : i+j < 512)
    (hit : xs[j]? = some child) (fits : Encode.Fits child) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Enter.loopPC
      iprop(s.own cpu ∗ block root 4096 (fill f i xs)) (rejectRows l) Advance.failPC
      iprop(t.own cpu ∗ block root 4096 (fill f i xs)) ∧ Rejected s t root d (i+j) (fill f i xs) := by
  apply reject cpu hc image p cov ram h hi
  exact Or.inr (by rw [valid hit fits]; decide)

end M0.Runtime.Kspace.Table.Loop
