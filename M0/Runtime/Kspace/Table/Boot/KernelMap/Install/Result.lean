import M0.Runtime.Kspace.Table.Boot.KernelMap.Install.Drop
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Input
import M0.Runtime.Kspace.Table.DirectMap.Empty.Link

/-! Unlock writes the flag at offset four, leaving the two-byte live count intact. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DescriptorMap.Regions (kernelLength)
open Iris Iris.BI Iris.ProofMode
open Report (Word)
open DirectMap
open Linear Linear.Fill

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u : State} {a word : PAddr} {img : Image} {inv : Cached.Inventory}

abbrev Dropped (t v : State) (inv : Cached.Inventory) :=
  Drop.PostAt t v cursorDepth (leaf inv) guard KA.kernelBase stop dropReturnPC

abbrev Back (b : BootConfig) (v w : State) (inv : Cached.Inventory) :=
  Release.Branch.Returned b v w (leaf inv) cursorDepth (fun a => a = leaf inv)

structure Unlocked (b : BootConfig) (z : State) (inv : Cached.Inventory) (a : PAddr) : Prop where
  stack : z.regs.get 2 = Stack.addr cursorDepth
  gp : z.regs.get 3 = KA.cpuLocal
  root : z.regs.get 8 = Slot.va a 0
  count : Word z.mem (Slot.pa b (leaf inv) 0) 2 144
  flag : Word z.mem (Unlock.flag b (leaf inv)) 1 0
  tags : ∀ i < 4, PadIntegral.Read imageBank z.mem (Drop.tag cursorDepth i) 8 0
  space : Walk.StackSpace z.mem
  tableEmpty : Word z.mem KernelFields.tablePA 8 0
  tableFlag : Word z.mem (KernelFields.tablePA+8) 4 0
  rcu : Word z.mem KernelFields.rcuPA 4 0
  cpus : Word z.mem (KA.highPA KA.numCpus) 4 (BitVec.ofNat 32 b.harts)
  guardWord : Has z.mem preemptPA 4
  caller : Record.Upper z.mem
  refs : Word z.mem (Slot.pa b a 5) 8 1

variable {v w z : State}

theorem releaseInput (live : Live img b u.mem a word inv) (out : Finished b u t word inv)
    (drop : Dropped t v inv) (p : Plan b) :
    Release.Branch.Base.Input b v (leaf inv) cursorDepth := by
  have held := (out.frame.header p live.held.frame live.held).keep p drop.writes (Nat.le_refl _)
  exact ⟨DescriptorMap.Drop.room,drop.stack,drop.space,held.frame,drop.descriptor,
    held.level,DescriptorMap.Drop.flag held⟩

/-- Releasing the guard may change descriptor locks, including the lock
in the root descriptor. The root reference lives in a separate word. -/
theorem refsAfter {m n : Memory} {allow : PAddr → Prop} (p : Plan b)
    (edit : Release.Branch.Edits b cursorDepth allow m n)
    (old : RootRef b m a) : RootRef b n a := by
  induction edit with
  | push write below => exact old.below p write (Nat.le_trans below (by decide +kernel))
  | unlock frame write _ _ =>
    have pos := Unlock.flag_nat frame p
    exact old.descriptor p frame write (by omega) (by omega)
  | seq _ _ first second => exact second (first old)

theorem backEmpty (p : Plan b) (drop : Dropped t v inv) (back : Back b v w inv) :
    Empty.Ready w cursorDepth := by
  refine ⟨(back.regs 2 (by decide)).trans drop.stack,?_⟩
  intro i bound
  have old := drop.empty i bound
  refine ⟨old.1,back.edits.keep p old.2 ?_ ?_⟩
  · rw [Drop.tagPosition cursorRoom bound]
    omega
  rw [Drop.tagPosition cursorRoom bound]
  have high : initStackPA.toNat + (cursorDepth + 96) + 8 ≤ Input.Tail.apPA.toNat := by decide +kernel
  omega

theorem released (live : Live img b u.mem a word inv) (out : Finished b u t word inv)
    (p : Plan b) (drop : Dropped t v inv) (back : Back b v w inv) (test : Empty.Post w z)
    (root : t.regs.get 8 = Slot.va a 0) : Unlocked b z inv a := by
  have ready := backEmpty p drop back
  have fields := out.frame.isa p live.held.frame live.stock.isa
  have old := fields.kernel
  refine ⟨(test.keeps 2 (by decide)).trans ready.stack,
    (test.keeps 3 (by decide)).trans (back.gp.trans ((drop.keeps 3 (by decide)).trans out.after.gp)),
    (test.keeps 8 (by decide)).trans ((back.regs 8 (by decide)).trans ((drop.keeps 8 (by decide)).trans root)),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [test.mem]
    have count := out.after.count
    rw [(batchSize inv word).2.1] at count
    exact preserveCount back.edits p live.held.frame (drop.writes.keep count
      (.inl (Nat.le_trans Cursor.Dfs.Root.stackBelow (live.held.frame.afterDataAt p 0 (by decide)))))
  · rw [test.mem]; exact back.unlocked
  · rw [test.mem]; exact ready.empty
  · rw [test.mem]; exact fun hit => back.edits.has (drop.space hit)
  · rw [test.mem]
    exact back.edits.keep p (drop.writes.keep old.tableEmpty (.inl (by decide +kernel)))
      (by decide +kernel) (by decide +kernel)
  · rw [test.mem]
    exact back.edits.keep p (drop.writes.keep old.tableFlag (.inl (by decide +kernel)))
      (by decide +kernel) (by decide +kernel)
  · rw [test.mem]
    exact back.edits.keep p (drop.writes.keep old.rcu (.inl (by decide +kernel)))
      (by decide +kernel) (by decide +kernel)
  · rw [test.mem]
    exact back.edits.keep p (drop.writes.keep fields.cpus (.inl (by decide +kernel)))
      (by decide +kernel) (by decide +kernel)
  · rw [test.mem]
    exact back.edits.has (drop.writes.has (out.frame.has live.stock.guardWord))
  · rw [test.mem]
    have upper := fields.caller
    exact ⟨back.edits.keep p (drop.writes.keep upper.ra (.inl (by decide +kernel)))
      (by decide +kernel) (by decide +kernel),back.edits.has (drop.writes.has upper.fp),
      back.edits.has (drop.writes.has upper.s1),back.edits.has (drop.writes.has upper.s2),
      back.edits.has (drop.writes.has upper.s3)⟩
  rw [test.mem]
  have refs := out.frame.rootRef p live.held.frame live.stock.slotRef
  exact (refsAfter p back.edits (refs.below p drop.writes (Nat.le_refl _))).count

end M0.Runtime.Kspace.Table.Boot.KernelMap
