import M0.Runtime.FrameAllocator.Drain.Prepare
import M0.Runtime.FrameAllocator.Drain.Step.Effects

/-! Return from one iteration with a concrete list model. The strict
gap between scheduled intervals ensures that remaining descriptors
are still unused, even across the low/high memory boundary. -/
namespace M0.Runtime.FrameAllocator.Drain
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools
open M0.Regions.Normalize Chunk
open Schedule (Job)
open Advance (value schedule)
open Lists (Model)
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {img : Image} {r : RegMap} {c : Cursors} {pool : FreeRAM}
    {s t u v q a : State} {m : Memory} {fresh : Bool} {model : Model} {x y : Job} {xs ys : List Job}

namespace Ready
variable (h : Ready b img c r x xs model s) (step : Step.Post b c x xs r model s t)
include h step

theorem serviceAfter : Service img t.mem := by
  obtain ⟨old,before⟩ := h.service.count
  exact ⟨h.service.stack.keep step.shape,step.ro h.service.ro,step.keep h.service.level,
    step.keep h.service.custom,step.keep h.service.current,step.serial h.service.serial,old,
    step.keep before⟩

theorem rest (p : Plan b) (supply : Captured.Supply b c pool)
    (suffix : (x::xs) <:+ schedule b c) : Pages b c xs t.mem := by
  intro j mem a start stop aligned
  obtain ⟨frame,cell⟩ := h.future mem a start stop aligned
  have gap := Advance.gap p supply suffix mem
  exact ⟨frame,step.cell p frame cell (Nat.le_trans (Nat.le_of_lt gap) start)⟩

theorem globals : Feed.Globals img t.mem false :=
  let live := h.serviceAfter step
  ⟨live.ro,live.level,live.custom,live.serial,live.current,live.count,step.unlocked,by intro e; contradiction⟩

theorem args (nextJob : xs.head? = some y) :
    Feed.Log.Ready t (value b c y).lo (value b c y).hi :=
  let selected := step.args y nextJob
  ⟨selected.regs.sp,selected.regs.traceLevel,selected.loArg,selected.hiArg,step.input.space,
    (h.globals step).level⟩

end Ready

theorem again (p : Plan b) (supply : Captured.Supply b c pool)
    (suffix : (x::y::ys) <:+ schedule b c)
    (h : Ready b img c r x (y::ys) model s) (step : Step.Post b c x (y::ys) r model s t)
    (charge : Account.Post img t u a (value b c y).lo (value b c y).hi false) :
    Ready b img c r y ys (Step.result b c x model) a := by
  have mem := suffix.mem (List.mem_cons_of_mem _ List.mem_cons_self)
  have gap := Advance.gap p supply suffix (y := y) List.mem_cons_self
  have caller : Caller b c r y t := ⟨step.input,step.saved,step.stack,step.args y rfl⟩
  have stack : Framed u.mem := by
    obtain ⟨_,_,_,_,_,_,_,_,feed,log,_⟩ := charge.trace
    exact (h.serviceAfter step).stack.keep (feed.shape.trans log.footprint.toShape)
  have pub := step.track h.pub
  exact prepare p supply mem caller stack ⟨_,step.published⟩ charge
    ⟨charge.keepFromEntry pub.beginAt,charge.keepFromEntry pub.endAt⟩
    ((h.rest step p supply suffix).account p charge)
    ((step.lists p).account p charge) (step.prior.resume rfl gap)

end M0.Runtime.FrameAllocator.Drain
