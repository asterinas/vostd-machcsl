import M0.Runtime.FrameAllocator.Drain.Step.Spec

namespace M0.Runtime.FrameAllocator.Drain.Step
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools M0.Regions.Normalize
open Chunk
open Schedule (Job)
open Advance (value)
open Lists (Model)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {b : BootConfig} {c : Cursors} {x : Job} {xs : List Job} {root callback : RegMap}
    {model : Model} {s t u v : State}

theorem restore (held : caller b c x root callback s.mem)
    (loop : Sequence.Post b callback (value b c x).lo (bytes b c x) (value b c x).hi model s u)
    (release : ReturnAdd.Post callback u v (model.amount + bytes b c x)) :
    Advance.Ready (layoutFor b).regions b c.low.tail c.high.tail x root v :=
  Advance.Held.finish (loop.preserve (caller b c x root callback) held
    (fun push live => Advance.Held.returned live push)) release

namespace Post
variable (step : Post b c x xs root model s t)
include step

theorem advance : ∃ v, Advance.Ready (layoutFor b).regions b c.low.tail c.high.tail x root v ∧
    Advance.Post 6 (lower b c.low.tail) (upper b c.high.tail) xs.head? root v t := by
  obtain ⟨_,_,v,held,loop,release,iter⟩ := step.trace
  exact ⟨v,restore held loop release,iter⟩

theorem input : Inputs (layoutFor b).regions b c.low.tail c.high.tail t.mem := by
  obtain ⟨_,ready,it⟩ := step.advance
  exact it.edit.inputs ready.input

theorem saved : Take.Saved (Take.called root) t.mem := by
  obtain ⟨_,ready,it⟩ := step.advance
  exact ready.saved.keep it.edit.broad

theorem stack : root.get 2 = KernelInit.linked.second := by
  obtain ⟨_,ready,_⟩ := step.advance
  exact ready.stack

theorem args (y : Job) (found : xs.head? = some y) :
    Sweep.Args 6 (lower b c.low.tail) (upper b c.high.tail) y t := by
  obtain ⟨_,_,it⟩ := step.advance
  exact it.args y found

theorem done (last : xs.head? = none) :
    ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], t.regs.get k = (Take.called root).get k := by
  obtain ⟨_,_,it⟩ := step.advance
  exact it.done last

theorem gp : t.regs.get 3 = KA.cpuLocal := by
  obtain ⟨_,_,_,_,_,release,it⟩ := step.trace
  exact it.gp.trans release.gp

theorem shape : Shape s.mem t.mem := by
  obtain ⟨_,_,_,_,loop,release,it⟩ := step.trace
  obtain ⟨_,publish,unlock⟩ := release.writes
  exact ((loop.shape.trans publish.toShape).trans unlock.toShape).trans it.edit.toShape

end Post
end M0.Runtime.FrameAllocator.Drain.Step
