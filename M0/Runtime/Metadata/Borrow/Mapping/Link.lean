import M0.Runtime.Metadata.Borrow.Mapping.Loop

/-! From an empty root slot to the end of the mapping loop. Keep the
failure path and the out-of-window memset call separate from success.
There is no assumption that table allocation will succeed. -/
namespace M0.Runtime.Metadata.Borrow.Mapping
open MachCSL LeanRV64D M0.Early M0.Mapped Pools Allocation
open Iris Iris.BI Iris.ProofMode
open Reserve (Level)
open Captured (Live Supply FrameWrites)
set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

open Captured.Demand (rootLeft total)
open Cursors (afterMetadata)

def demand (b : BootConfig) := rootLeft b 0
def dest (b : BootConfig) := endpoint (afterMetadata b) (demand b) Leaf.done

def remaining (b : BootConfig) := advance (afterMetadata b) (demand b)

def Post (b : BootConfig) (s : State) (r : FreeRAM) (tree : Tree.Model) (t : State) :=
  ∃ word, Policy s word ∧ Reached b Leaf.done (dest b) (complete b word (remaining b)) s r tree t

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {s u t : State}
    {i a pa pc exit word : PAddr} {l : Level} {bank : RamBank}
    {tree : Tree.Model} {n : Nat} {goal : Goal}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} {cpu : CPU} {real : BootImage}

def contract (cpu : CPU) (b : BootConfig) (s : State) (r : FreeRAM)
    (real : BootImage) : Binary.Contract GF where
  entry := Lookup.missPC
  pre := iprop(s.own cpu ∗ Traversal.ranges ∗ real.pool r.free)
  code := rows
  exitPC := dest b
  post := iprop% ∃ t f tree, ⌜Post b s f tree t⌝ ∗ t.own cpu ∗ resources real f tree

omit [Board] [BootWindow] [CurCtx] in
theorem initialCost (v : b.Valid) : demand b = rootLeft b 1 + 3 := by
  have pos : 0 < total b := (FrameMeta.countBounds v).1
  rw [demand,Captured.Demand.rootLeft_eq pos]
  simp only [Captured.Demand.middleLeft,Captured.Demand.lastLeft,Captured.Demand.root,
    Captured.Demand.middle,Captured.Demand.last,true_or,ite_true,Nat.zero_add]
  omega

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (ram : b.ram.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (coverage : Descriptor.covered b)
    (args : Captured.Args b s) (post : Resume.Post b s t)
    (supply : Supply b (afterMetadata b) r) (ext : Captured.Extensions t.mem)
    (real : BootImage) :
    (contract (GF := GF) cpu b t r real).Valid phys K cpu cfg := by
  obtain ⟨armed,word,isa⟩ := ext
  have policy : Policy t word := ⟨armed,isa⟩
  have hi : (0 : PAddr) < Descriptor.pages b :=
    (Tree.loopBound p.valid).mpr (FrameMeta.countBounds p.valid).1
  have run := first (real := real) hc image ram access p coverage args post supply policy
    (loop hc image ram access p coverage hi)
  unfold Binary.Contract.Valid
  dsimp only [contract,dest]
  rw [initialCost p.valid]
  unfold path at run
  apply run.consequence
  · unfold resources
    iintro ⟨Ht,Hranges,Hfree⟩
    iframe Ht Hfree
    iapply Tree.emptyTree.2 $$ Hranges
  unfold result
  iintro ⟨%u,%f,%m,%finish,Hu,Hpool⟩
  iexists u, f, m
  iframe Hu Hpool
  ipureintro
  refine ⟨word,policy,?_⟩
  rw [dest,remaining,initialCost p.valid]
  exact finish

end M0.Runtime.Metadata.Borrow.Mapping
