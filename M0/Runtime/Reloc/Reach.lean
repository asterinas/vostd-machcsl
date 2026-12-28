import M0.Runtime.Reloc.Snapshot
import M0.DeviceTree.Node.Published

/-! Stop concrete execution at the entry to Fdt::cpus, before the
processor count is known. Recover exactly the local memory and calling
convention needed by the symbolic traversal. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Snapshot
open Allocation Allocation.Processors

def prepared (pa : PAddr) (dt : File) (img : Image) (b : BootConfig) (s : State) :=
  match recover pa dt img s.mem with
  | none => false
  | some (st,rest) =>
    decide (Ready b s.regs (Node.Cpus.memory st (Node.blob pa dt :: data pa dt img rest)))

/-- The ISA probe calls Fdt::cpus earlier with a different continuation.
Start the final search at count_processors to select the counting pass. -/
def searchFrom (start : PAddr) (pa : PAddr) (dt : File) (img : Image) (b : BootConfig) (s : State)
    (budget : Nat) : Option Nat := do
  let entry ← Coverage.search program b.ram start KA.processorCount s budget
  let hit ← Coverage.search program b.ram KA.processorCount KA.cpus entry.state (budget-entry.blocks)
  if prepared pa dt img b hit.state then some (entry.blocks+hit.blocks) else none

def search := searchFrom KA.nodeFind

variable {dt : File} {pa : PAddr} {img : Image} {b : BootConfig} {s : State}
  {n budget : Nat}

def ReachedFrom (start : PAddr) (pa : PAddr) (dt : File) (img : Image) (b : BootConfig) (s : State) (n : Nat) :=
  ∃ t r st m, program.run b.ram start s n = some (KA.cpus,t) ∧
    Node.PublishedFrom pa dt m img ∧
    AtCpus b (Stack.frame r st (Node.blob pa dt :: m)) ∧
    View.simulation.holds (Stack.frame r st (Node.blob pa dt :: m)) t

def Reached := ReachedFrom KA.nodeFind

theorem fromSearch {start : PAddr} (space : Space b s.mem) (h : searchFrom start pa dt img b s budget = some n) :
    ReachedFrom start pa dt img b s n := by
  unfold searchFrom at h
  obtain ⟨entry,arrived,more⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hit,found,ok⟩ := Option.bind_eq_some_iff.mp more
  split at ok
  case isFalse => contradiction
  rename_i ready
  obtain rfl := Option.some.inj ok
  have left : program.run b.ram start s entry.blocks = some (KA.processorCount,entry.state) := by
    rw [← Coverage.run_eq,(Coverage.search_sound arrived).2]; rfl
  have right : program.run b.ram KA.processorCount entry.state hit.blocks = some (KA.cpus,hit.state) := by
    rw [← Coverage.run_eq,(Coverage.search_sound found).2]; rfl
  have run := Replay.Program.chain left right
  have sp := space.transport (runShape run)
  unfold prepared at ready
  split at ready
  case h_1 => contradiction
  rename_i st rest hr
  obtain ⟨shape,rel⟩ := recover_ok sp.sep hr
  exact ⟨_,hit.state.regs,st,data pa dt img rest,run,⟨rest,rfl⟩,
    Ready.atCpus (of_decide_eq_true ready) (sp.transport shape),rfl,rel⟩

theorem search_sound (space : Space b s.mem) (h : search pa dt img b s budget = some n) :
    Reached pa dt img b s n := fromSearch space h

/-- Split or extend a prefix at a previously verified dispatcher boundary. -/
theorem splitAt {mid : PAddr} {t : State} {k : Nat}
    (first : program.run b.ram KA.nodeFind s k = some (mid,t)) :
    Reached pa dt img b s (k+n) ↔ ReachedFrom mid pa dt img b t n := by
  unfold Reached ReachedFrom
  simp only [Replay.Program.run_add,first,Option.bind_some]

end Snapshot

end M0.Runtime.Reloc
