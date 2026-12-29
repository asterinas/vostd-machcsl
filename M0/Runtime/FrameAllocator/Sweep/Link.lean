import M0.Runtime.FrameAllocator.Sweep.Proof
import M0.Runtime.FrameAllocator.Feed.Spec

/-! The next call is synchronized with the pure suffix. The
nonempty interval predicate also gives the order test used by
the trait object dispatch. -/
namespace M0.Runtime.FrameAllocator.Sweep
open MachCSL M0.Early M0.Mapped Metadata Metadata.Borrow Allocation Pools
open M0.Regions.Normalize Iris
open Scan (Interval)
open Schedule (Job pending)

variable {rs : List Region} {j n : Nat} {s : State} {a : Arena} {low high : PAddr}
    {lo hi : Interval} {x : Job}

theorem Args.ordered (args : Args n lo hi x s) :
    (x.value lo hi).lo < (x.value lo hi).hi :=
  of_decide_eq_true (show decide ((x.value lo hi).lo < (x.value lo hi).hi) = true from
    Iterator.Arguments.positive args)

theorem Args.log (args : Args n lo hi x s) (space : Walk.StackSpace s.mem)
    (level : Report.Word s.mem Logger.logPA 1 8) :
    Feed.Log.Ready s (x.value lo hi).lo (x.value lo hi).hi := by
  unfold Args at args
  exact ⟨args.regs.sp,args.regs.traceLevel,args.loArg,args.hiArg,space,level⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (input : Inputs rs a low high s.mem) (h : Find.Ready rs j s) :
    (contract (GF := GF) cpu rs j (lower a low) (upper a high) s).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (run input h)

end M0.Runtime.FrameAllocator.Sweep
