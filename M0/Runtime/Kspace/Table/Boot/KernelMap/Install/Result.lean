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

structure Unlocked (b : BootConfig) (z : State) (inv : Cached.Inventory) : Prop where
  stack : z.regs.get 2 = Stack.addr cursorDepth
  gp : z.regs.get 3 = KA.cpuLocal
  count : Word z.mem (Slot.pa b (leaf inv) 0) 2 144
  flag : Word z.mem (Unlock.flag b (leaf inv)) 1 0
  tags : ∀ i < 4, PadIntegral.Read imageBank z.mem (Drop.tag cursorDepth i) 8 0

variable {v w z : State}

theorem releaseInput (live : Live img b u.mem a word inv) (out : Finished b u t word inv)
    (drop : Dropped t v inv) (p : Plan b) :
    Release.Branch.Base.Input b v (leaf inv) cursorDepth := by
  have held := (out.frame.header p live.held.frame live.held).keep p drop.writes (Nat.le_refl _)
  exact ⟨DescriptorMap.Drop.room,drop.stack,drop.space,held.frame,drop.descriptor,
    held.level,DescriptorMap.Drop.flag held⟩

theorem countAfter {m n : Memory} {x : BitVec 16} (p : Plan b) (frame : Slot.Frame b a)
    (edit : Release.Branch.Edits b cursorDepth (fun q => q = a) m n)
    (old : Word m (Slot.pa b a 0) 2 x) : Word n (Slot.pa b a 0) 2 x := by
  induction edit with
  | push write below =>
    exact write.keep old (.inl (Nat.le_trans below (Nat.le_trans (by decide +kernel)
      (frame.afterDataAt p 0 (by decide)))))
  | unlock f write _ eq =>
    change _ = a at eq
    subst a
    exact write.keep old (.inr (by rw [Unlock.flag_nat frame p]; omega))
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
    (p : Plan b) (drop : Dropped t v inv) (back : Back b v w inv) (test : Empty.Post w z) :
    Unlocked b z inv := by
  have ready := backEmpty p drop back
  refine ⟨(test.keeps 2 (by decide)).trans ready.stack,
    (test.keeps 3 (by decide)).trans (back.gp.trans ((drop.keeps 3 (by decide)).trans out.after.gp)),
    ?_,?_,?_⟩
  · rw [test.mem]
    have count := out.after.count
    rw [(batchSize inv word).2.1] at count
    exact countAfter p live.held.frame back.edits (drop.writes.keep count
      (.inl (Nat.le_trans Cursor.Dfs.Root.stackBelow (live.held.frame.afterDataAt p 0 (by decide)))))
  · rw [test.mem]; exact back.unlocked
  rw [test.mem]; exact ready.empty

end M0.Runtime.Kspace.Table.Boot.KernelMap
