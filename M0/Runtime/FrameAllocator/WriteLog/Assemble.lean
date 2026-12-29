import M0.Runtime.FrameAllocator.WriteLog.Pairs

/-! The save area and argument array occupy disjoint ranges inside
the same stack frame. In particular the tag byte survives all SDs. -/
namespace M0.Runtime.FrameAllocator.WriteLog
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open FrameMeta (csrPC setupPC shiftPC formatPC)
open Report (Word)
open PadIntegral (Read)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

def assembly (d : Place) (r : RegMap) := built d (selected d (setup d r))

structure Built (d : Place) (s t : State) : Prop where
  regs : t.regs = assembly d s.regs
  port : Word t.mem Rust.serialPA 4 2
  saved : Saved t.mem s.regs d
  args : Args t.mem d
  writes : Writes s.mem t.mem (physical d.stack) 112

variable {d : Place} {s : State} {m : Memory} {lo hi : PAddr}

private theorem complete (saved : Dispatched d s m) (chosen : Picked d m (picked d m))
    (space : Walk.StackSpace (picked d m)) (serial : Word s.mem Rust.serialPA 4 2) :
    Built d s ⟨assembly d s.regs,install (picked d m) (layout d)⟩ := by
  have slots := StackStores.ready (layout d) space (by cases d <;> kernel_rfl)
  have sep : ((layout d).map Prod.fst).Pairwise Borrow.disjoint := by cases d <;> decide +kernel
  have argsEdit := StackStores.footprint (picked d m) (layout d) (physical (d.stack+16)) 72
    (by cases d <;> kernel_rfl)
  have area := chosen.writes.trans (argsEdit.widen (by cases d <;> decide +kernel) (by cases d <;> decide +kernel))
  have edit : Writes s.mem (install (picked d m) (layout d)) (physical d.stack) 112 :=
    (saved.writes.widen (by cases d <;> decide +kernel) (by cases d <;> decide +kernel)).trans
      (area.widen (by cases d <;> decide +kernel) (by cases d <;> decide +kernel))
  have payload : Word (install (picked d m) (layout d)) (physical (d.stack+32)) 8 (d.record+16) := by
    apply preserve _ chosen.ptr
    intro item hit
    simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases d <;> decide +kernel
  refine ⟨rfl,edit.keep serial ?_,⟨area.keep saved.saved.link ?_,area.keep saved.saved.s0 ?_,
    area.keep saved.saved.s1 ?_⟩,
    ⟨argsEdit.keep chosen.level ?_,(StackStores.read slots sep 0 _ _).2,
      (StackStores.read slots sep 1 _ _).2,payload,(StackStores.read slots sep 2 _ _).2,
      (StackStores.read slots sep 3 _ _).2,(StackStores.read slots sep 4 _ _).2,
      (StackStores.read slots sep 5 _ _).2,(StackStores.read slots sep 6 _ _).2,
      (StackStores.read slots sep 7 _ _).2⟩,edit⟩
  all_goals cases d <;> decide +kernel

theorem assemble (h : Ready s lo hi d) (byte : Word s.mem Rust.serialPA 1 2) :
    ∃ t, Early.run KA.writeLog s sites imageBank = some (csrPC,t) ∧ Built d s t := by
  obtain ⟨m,first,saved⟩ := dispatch h
  obtain ⟨second,chosen⟩ := pickRun h saved
  have room : Walk.StackSpace (picked d m) := fun slot =>
    chosen.writes.has (saved.writes.has (h.space slot))
  have live := chosen.writes.keep (saved.writes.keep byte (by cases d <;> decide +kernel))
    (by cases d <;> decide +kernel)
  have third := pairRun d (r := selected d (setup d s.regs)) room live rfl rfl rfl rfl rfl
  refine ⟨_,?_,complete saved chosen room h.serial⟩
  rw [sites,← List.take_append_drop 7 FrameMeta.Sites.fallback]
  exact Early.run_chain first (Early.run_chain second third)

end M0.Runtime.FrameAllocator.WriteLog
