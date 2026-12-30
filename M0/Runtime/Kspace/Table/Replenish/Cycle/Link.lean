import M0.Runtime.Kspace.Table.Replenish.Cycle.Full

/-! Iterate the actual allocator, advance and table-entry instruction
windows without duplicating their code resources. Each complete batch
advances the root index by eight. The final batch leaves any unspent
pages in the cache and returns through the saved caller registers. -/
namespace M0.Runtime.Kspace.Table.Replenish.Cycle
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Pool.Transfer.Pools (View)
open Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

def runRows (rows : Switch.Code) := rows ++ (Cached.resumeRows ++ Cached.finalRows)

variable {img : Image} {b : BootConfig} {s : State} {root : PAddr} {d i : Nat}
    {x : BitVec 32} {l : BitVec 8} {n : BitVec 16} {regs : RegMap}
    {inv : Cached.Inventory} {y : View} {history : Refill.History} {f : Bytes}
    {rows : Switch.Code}

private theorem count (n : BitVec 16) (more : i+8 < 512) :
    n+8+BitVec.ofNat 16 (512 - (i+8)) = n+BitVec.ofNat 16 (512 - i) := by
  rw [BitVec.add_assoc,show 512 - i = 8 + (512 - (i+8)) by omega,BitVec.ofNat_add]
  rfl

private theorem embed {xs : Switch.Code} (h : xs ⊆ runRows rows) :
    xs ++ runRows rows ⊆ runRows rows := fun _ mem => (List.mem_append.mp mem).elim (h ·) id

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} {real : BootImage}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem certified (elf : Next.ImageOK img) (cb : Step (GF := GF) img b cpu cfg rsw real rows)
    (ex : Cached.Exhausted img b regs s root d i x l n f inv y history)
    (deep : 432 ≤ d) (inner : l ≠ 1) (small : n.toNat ≤ i) (hi : i < 512)
    (room : Budget y (rounds i)) (ok : check b d y (rounds i) = true) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.allocator
      iprop((s.own cpu ∗ block root 4096 f) ∗ Cached.assets real inv)
      (runRows rows) (Leave.exitPC regs)
      iprop(∃ t : State, ⌜Cached.Closed img b regs t root x l (n + BitVec.ofNat 16 (512 - i))
          (output i f inv y history).cache (output i f inv y history).view
          (output i f inv y history).history ∧
          Installed b root i f inv (output i f inv y history)⌝ ∗
        (t.own cpu ∗ block root 4096 (output i f inv y history).page) ∗
          Cached.assets real (output i f inv y history).cache) := by
  generalize eq : rounds i = k at room ok
  induction k generalizing s i n f inv y history with
  | zero => unfold rounds at eq; omega
  | succ k ih =>
    obtain ⟨valid,rest⟩ := checked ok room
    rcases Nat.lt_or_ge (i+8) 512 with more | stop
    · have path := full cpu hc image p cov ram elf cb ex deep inner small more valid
      rw [output_more more]
      refine Replay.Program.embedTransition (xs := (rows ++ Cached.resumeRows) ++ runRows rows) ?_
        (embed (List.append_subset.mpr ⟨List.subset_append_left ..,
          fun _ hit => List.mem_append_right _ (List.mem_append_left _ hit)⟩))
      refine Binary.path.bind (post := fun t =>
          Cached.Exhausted img b regs t root d (i+8) x l (n+8) (Cached.filled f i (selected y))
            (drained inv y) (after y) (history.take (selected y) 3) ∧
          Cached.Refilled b root inv.pool (selected y) inv.count (after y))
        (own := fun t => iprop((t.own cpu ∗ block root 4096 (Cached.filled f i (selected y))) ∗
          Cached.assets real (drained inv y))) path ?_
      rintro t ⟨nextState,batch⟩
      rw [← count n more]
      have fewer : rounds (i+8) = k := Nat.succ.inj ((rounds_more more).symm.trans eq)
      have tail := ih nextState (less small more) more fewer (room.step (shared ex)) rest
      apply tail.consequence .rfl
      iintro ⟨%z,%done,H⟩
      iexists z
      iframe H
      ipureintro
      exact ⟨done.1,Installed.more (Nat.le_of_lt more) batch done.2⟩
    have start := cb ex deep inner small hi valid
    refine Replay.Program.embedTransition (xs := rows ++ runRows rows) ?_
      (embed (List.subset_append_left ..))
    refine Binary.path.bind (post := fun t => Issued img b regs t root d i x l n inv y history)
      (own := fun t => iprop((t.own cpu ∗ block root 4096 (Loop.insert f i (selected y))) ∗
        Cached.assets real (Cached.received inv.pool (selected y) inv.count inv.used))) start ?_
    intro v issued
    obtain ⟨u,m,iter,back,reserve,pages,ro,effect,batch,archive,cell⟩ := issued
    have path := Cached.complete (rsw := rsw) cpu hc image p cov ram elf (by omega)
      iter back reserve pages ro effect batch inner small hi stop ex.clear real inv.used archive cell
    rw [output_last hi stop]
    refine Replay.Program.embedTransition (xs := Cached.finalRows) ?_
      (fun _ hit => List.mem_append_right _ (List.mem_append_right _ hit))
    apply path.consequence .rfl
    dsimp only [last]
    iintro ⟨%z,%done,H⟩
    iexists z
    iframe H
    ipureintro
    exact ⟨done,Installed.final hi stop batch⟩

theorem run (elf : Next.ImageOK img) (cb : Step (GF := GF) img b cpu cfg rsw real rows)
    (ex : Cached.Exhausted img b regs s root d i x l n f inv y history)
    (deep : 432 ≤ d) (inner : l ≠ 1) (small : n.toNat ≤ i) (hi : i < 512)
    (room : Budget y (rounds i)) (ok : check b d y (rounds i) = true) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.allocator
      iprop((s.own cpu ∗ block root 4096 f) ∗ Cached.assets real inv)
      (runRows rows) (Leave.exitPC regs)
      iprop(∃ t : State, ⌜Cached.Closed img b regs t root x l (n + BitVec.ofNat 16 (512 - i))
          (output i f inv y history).cache (output i f inv y history).view
          (output i f inv y history).history⌝ ∗
        (t.own cpu ∗ block root 4096 (output i f inv y history).page) ∗
          Cached.assets real (output i f inv y history).cache) := by
  apply (certified cpu hc image p cov ram elf cb ex deep inner small hi room ok).consequence .rfl
  iintro ⟨%t,%done,H⟩
  iexists t
  iframe H
  ipureintro
  exact done.1

end M0.Runtime.Kspace.Table.Replenish.Cycle
