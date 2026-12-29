import M0.Runtime.Metadata.Borrow.Mapping.Hit

/-! The descriptor loop exits after exactly the advertised number of
leaf stores or at the first request without a usable child. The
induction measure counts remaining descriptor pages, independent of
the number of page tables that can still be allocated. -/
namespace M0.Runtime.Metadata.Borrow.Mapping
open MachCSL LeanRV64D M0.Early M0.Mapped Pools Allocation
open Iris Iris.BI Iris.ProofMode
open Reserve (Level)
open Captured (Live Supply FrameWrites)
set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

open Captured (target)
open Captured.Demand (rootLeft total)

def complete (b : BootConfig) (word : PAddr) (c : Cursors) : Goal :=
  fun r tree t => ∃ i, Stored b i word c r tree t ∧
    i+1 = Descriptor.pages b ∧ i.toNat+1 = total b

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {s u t : State}
    {i a pa pc exit word : PAddr} {l : Level} {bank : RamBank}
    {tree : Tree.Model} {n : Nat} {goal : Cursors → Goal}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} {cpu : CPU} {real : BootImage}

omit [BootWindow] in
theorem finish (last : i+1 = Descriptor.pages b) (full : i.toNat+1 = total b) :
    Later cpu cfg K real b i word (rootLeft b (i.toNat+1)) Leaf.done (complete b word) := by
  intro c r tree u stored
  unfold path
  rw [Leaf.exitPC last,full,show rootLeft b (total b) = 0 by simp [rootLeft],endpoint_zero,advance]
  intro img _
  unfold Binary.resumeAt result
  iintro ⟨_,Hc,Hclk,Hp,Hk,⟨Hu,Hr⟩,HΦ⟩
  iapply HΦ $$ Hc Hclk Hp Hk
  iexists u, r, tree
  iframe Hu Hr
  ipureintro
  exact ⟨.refl _,.inl ⟨rfl,i,stored,last,full⟩⟩

theorem restart (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (ram : b.ram.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (coverage : Descriptor.covered b) (hi : i+1 < Descriptor.pages b)
    (advance : (i+1).toNat = i.toNat+1)
    (cont : Later cpu cfg K real b (i+1) word (rootLeft b ((i+1).toNat+1)) exit goal) :
    Later cpu cfg K real b i word (rootLeft b (i.toNat+1)) exit goal := by
  intro c r tree t stored
  obtain ⟨mapped,supply,policy,s,live,leaf⟩ := stored
  rw [← advance] at mapped
  obtain ⟨upper,rfl⟩ : ∃ upper, tree = some upper := by
    cases tree with
    | none =>
      have zero := mapped.rootMiss.mp rfl
      unfold Captured.Demand.root at zero
      omega
    | some upper => exact ⟨_,rfl⟩
  have backedge := Next.valid cpu hc image access p coverage hi (Next.afterLeaf live leaf)
    (mapped.top.page rfl)
  unfold Binary.Contract.Valid at backedge
  dsimp only [Next.contract] at backedge
  rw [Leaf.repeatPC (BitVec.ne_of_lt hi),← advance,mapped.remaining p coverage hi]
  refine readCell backedge nextRows (fun e => e.mem) (Tree.rootRead upper) ?_
  intro u loaded
  have keep := policy.keep (u := u) (by rw [loaded.mem]; exact .refl _)
  exact rootHit hc image ram access p coverage ⟨hi,mapped⟩ loaded.live supply keep loaded.input cont

theorem loop {i : PAddr} (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (ram : b.ram.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (coverage : Descriptor.covered b) (hi : i < Descriptor.pages b) :
    Later cpu cfg K real b i word (rootLeft b (i.toNat+1)) Leaf.done (complete b word) := by
  have bound := (Tree.loopBound p.valid).mp hi
  have count : (Descriptor.pages b).toNat = total b := (Descriptor.sizes p.valid).2.2.1
  have advance : (i+1).toNat = i.toNat+1 := by
    rw [BitVec.toNat_add]
    change (i.toNat + 1) % 2^64 = _
    rw [Nat.mod_eq_of_lt]
    have := (Descriptor.pages b).isLt
    omega
  intro c r tree u stored
  by_cases last : i.toNat+1 = total b
  · exact finish (BitVec.eq_of_toNat_eq (advance.trans (last.trans count.symm))) last stored
  have more : i+1 < Descriptor.pages b := (Tree.loopBound p.valid).mpr (by omega)
  exact restart hc image ram access p coverage more advance
    (loop hc image ram access p coverage more) stored
termination_by total b - i.toNat
decreasing_by omega

end M0.Runtime.Metadata.Borrow.Mapping
