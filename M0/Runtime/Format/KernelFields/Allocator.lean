import M0.Runtime.Format.Allocator
import M0.Runtime.Format.KernelFields.Static
import Batteries.Tactic.OpenPrivate

/-! The log and descriptor setup retain the loaded offset and the
published rows. Reuse the existing write traces over the entire borrow
through the call of the descriptor mapper. -/
namespace M0.Runtime.KernelFields
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Node (frame)
open private M0.Runtime.Format.Console.offStack from M0.Runtime.Format.Resume

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

variable {b : BootConfig} {s t u v z : State}
    {regs q : RegMap} {xs ys data : Bytes} {m rest : Memory}

/-- Facts at the caller's descriptor construction exit. -/
structure Seed (s : State) : Prop where
  fields : KernelFields s.mem
  stack : s.regs.get 2 = FrameMeta.metaSP
  gp : bootGP s.regs

theorem Seed.fromLog (p : Plan b) (initial : Initial (frame regs xs m).mem)
    (release : Format.Console.Unlock.Post b ys m q rest)
    (ready : Format.Console.DescriptorReady b (frame q ys rest))
    (done : Descriptor.Done b (frame q ys rest) data s) : Seed s := by
  have retained : Initial (frame q ys rest).mem := by
    intro a k value cell
    have old := initial cell
    cases cell <;>
      exact release.writes.keep (M0.Runtime.Format.Console.offStack old) (by decide +kernel)
  refine ⟨?_,done.stack,done.gp.trans ready.gp⟩
  apply (ofTable ready.early retained).move
  intro a k value cell old
  exact Borrow.preserved p done old (by cases cell <;> decide +kernel)

theorem Seed.prepare (h : Seed s) {n : BitVec 32}
    (entry : Input.entered s t n) (walk : Writeback.Post t u)
    (published : Publish.Post u v KA.rootPageTable) (args : Captured.Args b v)
    (resumed : Resume.Post b v z) : KernelFields z.mem := by
  obtain ⟨w,_,_,called,_,updated,_,locked,root⟩ := entry
  have gp : bootGP w.regs := by
    unfold bootGP
    rw [called.regs]
    exact h.gp
  have keep := Captured.preserved gp updated locked root walk published
  have edit := resumed.footprint args
  apply h.fields.move
  intro a k value cell old
  have first := called.offFrame h.stack old (by cases cell <;> decide +kernel)
  have second := keep.keep first (by cases cell <;> decide +kernel)
  exact edit.keep second (by cases cell <;> decide +kernel)

end M0.Runtime.KernelFields
