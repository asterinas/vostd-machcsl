import M0.Code.Advance
import M0.Runtime.Init.CpuLocal.Memory

/-! Register preservation facts for the parser certificates. The reset
proof carries this information through each intermediate assertion. -/
namespace M0.CpuLocal
open MachCSL LeanRV64D M0.Bare M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem established (l : KernelLayout) (r : RegMap) :
    (Bss.rustState l r).get 3 = l.cpuLocal := by rfl

/-- The shared table covers chosen, arguments, the memory iterator,
the reserved-memory search and collection. -/
def parserTables : List Blocks :=
  [Early.Sites.all, Args.table, Search.table, Dram.Sites.all,
   Reserved.table, Collect.table, Normalize.Align.all, Normalize.Merge.all]

theorem parser_keeps : parserTables.all (fun table => keeps 3 table.flatten) = true := by
  decide +kernel

theorem parser_preserves {table : Blocks} (ht : table ∈ parserTables)
    (idx : List Nat) {pc pf : Addr} {s t : State}
    (h : Early.run pc s (replay table idx) = some (pf,t)) :
    t.regs.get 3 = s.regs.get 3 :=
  replay_preserves (ks := [3]) idx (by
    simp only [keepsRegs, List.all_cons, List.all_nil, Bool.and_true]
    exact List.all_eq_true.mp parser_keeps table ht) h 3 (by simp)

theorem chosen_keeps : keeps 3 chosenSites = true := by
  have ht : keeps 3 Early.Sites.all.flatten = true :=
    List.all_eq_true.mp parser_keeps _ (List.mem_cons_self ..)
  rw [chosenSites, keeps, List.all_append, Bool.and_eq_true]
  exact ⟨by decide +kernel,keeps_replay ht route⟩

theorem args_keeps : keeps 3 Args.program = true :=
  keeps_replay (List.all_eq_true.mp parser_keeps _ (.tail _ (.head _))) _

theorem setup_keeps : keeps 3 (Regions.sites ++ prologue ++ Regions.callSites ++
    Normalize.callSites ++ Normalize.Restore.sites) = true := by decide +kernel

theorem buffers_preserve (r : RegMap) (xs : Bytes) :
    (Regions.finished (frameRegs (called r)) xs).get 3 = r.get 3 ∧
    (Normalize.finished r xs).get 3 = r.get 3 ∧
    (Normalize.copied r xs).get 3 = r.get 3 := ⟨rfl,rfl,rfl⟩

theorem epilogues_preserve (r old : RegMap) (save lo hi : Bytes)
    (hr : r.get 2 = Normalize.sp) (ho : Regions.ready old)
    (hs : read save 0x40 8 = (rv_next% Regions.entry [370])) :
    (Normalize.Restore.restored (Normalize.Restore.state r old save lo hi)).get 3 = r.get 3 :=
  run_preserves (k := 3) (by decide +kernel)
    (Normalize.Restore.execute r old save lo hi hr ho hs).1

end M0.CpuLocal

namespace M0

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

/-- Distinct instruction starts through the call to frame::meta::init. -/
def metaPCs := cpuLocalPCs ++ CpuLocal.publishRows.map Prod.fst

theorem meta_count : metaPCs.length = 4208 ∧ metaPCs.Nodup :=
  ⟨by decide +kernel, (Early.fresh_sound 0 _ (by decide +kernel)).1⟩

end M0
