import M0.Runtime.Verification

/-! Compose proofs about the ordinary block interpreter before relating
them to MachCSL. No budget, bitmap or decision procedure occurs in the
precondition of a segment. The postcondition retains the exact state. -/

namespace M0.Runtime
open MachCSL LeanRV64D Iris

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem Replay.Program.chain {p : Replay.Program} {bank : RamBank} {pc mid dest : PAddr}
    {s t u : Early.State} {m n : Nat} (left : p.run bank pc s m = some (mid, t))
    (right : p.run bank mid t n = some (dest, u)) :
    p.run bank pc s (m+n) = some (dest, u) := by
  rw [Replay.Program.run_add, left]
  exact right

/-- A block invariant indexed by the loop counter. The registers and
memory can depend on the iteration. Each iteration can use a different
number of blocks. -/
theorem Replay.Program.iterate {p : Replay.Program} {bank : RamBank}
    {pc : PAddr} {s : Early.State} {n : Nat} (inv : Nat → Early.State → Prop)
    (start : inv 0 s)
    (advance : ∀ j < n, ∀ t, inv j t → ∃ k u, p.run bank pc t k = some (pc,u) ∧ inv (j+1) u) :
    ∃ k u, p.run bank pc s k = some (pc,u) ∧ inv n u := by
  induction n with
  | zero => exact ⟨0,s,rfl,start⟩
  | succ n ih =>
    obtain ⟨k,t,ht,it⟩ := ih fun j hj => advance j (by omega)
    obtain ⟨l,u,hu,iu⟩ := advance n (by omega) t it
    exact ⟨k+l,u,chain ht hu,iu⟩

namespace Input
variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {img : Image} {pc : PAddr} {t : Early.State} {n : Nat}

/-- At this checkpoint the exact run equation uniquely identifies the
registers and memory. There is no additional Boolean observation. -/
def segmentGoal (pc : PAddr) (n : Nat) : Goal := ⟨n,pc,fun _ => true⟩

private theorem accepts_segment
    (h : program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
      some (pc,t)) :
    i.accepts k img program (segmentGoal pc n) = true := by
  simp only [accepts, segmentGoal, Replay.Program.executeCached_eq, h, beq_self_eq_true, Bool.and_true]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def segmentPoint (img : Image) (pc : PAddr) (n : Nat) : Checkpoint GF :=
  i.tailPoint k img program (segmentGoal pc n)

variable [Reset.StubWindow]

theorem bootSegment (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config)
    (h : program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
      some (pc,t)) :
    i.bootTo k a img (i.segmentPoint (GF := GF) k img pc n) :=
  i.bootRun k img program _ a args linked.toProgramCode fits
    (i.tailFits linked.tailLayout fits space) (i.accepts_segment k h)

theorem supervisorSegment (linked : Linked img) (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) (space : room i.config)
    (h : program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
      some (pc,t)) :
    i.supervisorTo k img (i.segmentPoint (GF := GF) k img pc n) :=
  i.supervisorRun k img program _ linked.toProgramCode fits reserved mapped
    (i.tailFits linked.tailLayout fits space) (i.accepts_segment k h)

end Input
end M0.Runtime
