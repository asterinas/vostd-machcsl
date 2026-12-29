import M0.Runtime.Metadata.ReturnMeta.Code
import M0.Runtime.Format.Preserve
import M0.Runtime.EarlyBootPost

/-! Recover the nested format string and its argument array at the first
call, for every input satisfying the geometry checks. Use the existing
metadata scan conditions and transfer the argument and saved-register words through the
serial lock and the simulation to the complete memory. -/
namespace M0.Runtime.Metadata
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Rust.PostFdt Report Geometry

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable {b : BootConfig} {r : RegMap} {m : Memory} {s t : State} {vs : Bytes}

private theorem pairAtLog (valid : (layoutFor b).Valid) (link : r.get 1 = ReturnMeta.exitPC)
    (sp : r.get 2 = KernelInit.linked.second) (gp : bootGP r) (source : Source b m) :
    ∃ t, program.run b.ram KA.frameMeta ⟨r,m⟩ 57 = some (KA.fmtWrite,t) ∧ LogInputs t.mem ∧
      Caller.Saved r t.mem ∧ LogFlags t.mem := by
  obtain ⟨xs,ys,vs,rel,hv⟩ := source.small
  obtain ⟨⟨q,u⟩,exec,ready,hi,_,⟨pair,saved⟩,x,y,mem⟩ := scan valid r xs ys link sp gp hv
  change u = work x y vs at mem
  subst u
  obtain ⟨ha,hs,hg⟩ := ready
  obtain ⟨final,_⟩ := logCall b q (work x y vs) ha hs hg hi serial
  have locked : LogInputs (acquire (work x y vs)) :=
    ⟨⟨Allocation.other pair.1.1 (by decide +kernel) _,Allocation.other pair.1.2 (by decide +kernel) _⟩,
      Allocation.other pair.2 (by decide +kernel) _⟩
  have regs : Caller.Saved r (acquire (work x y vs)) :=
    saved.transport fun word _ top =>
      Allocation.other word (.inr (Nat.le_trans top (by decide +kernel))) _
  have level : Word (work x y vs) Logger.logPA 1 8 :=
    containsWord (disjoint x y vs) (by simp [work,fixed])
  have custom : Word (work x y vs) flag 1 0 :=
    containsWord (disjoint x y vs) (by simp [work,fixed])
  have flags : LogFlags (acquire (work x y vs)) :=
    ⟨Allocation.other level (by decide +kernel) _,Allocation.other custom (by decide +kernel) _⟩
  have start : View.simulation.holds ⟨r,work xs ys vs⟩ ⟨r,m⟩ := ⟨rfl,rel⟩
  obtain ⟨v,run,related⟩ := View.simulation.run start (Replay.Program.chain exec final)
  exact ⟨v,run,⟨⟨View.simulation.word related.2 locked.1.1,View.simulation.word related.2 locked.1.2⟩,
    View.simulation.word related.2 locked.2⟩,regs.transport fun word _ _ =>
      View.simulation.word related.2 word,
    View.simulation.word related.2 flags.level,
    View.simulation.word related.2 flags.custom⟩

theorem pairAtFormat (p : Allocation.Plan b) (bound : metaStart b ≤ Allocation.linearLimit)
    (space : Allocation.Space b s.mem) (args : Arguments b s)
    (run : program.run b.ram Allocation.invoke s (suffixBlocks b) = some (KA.fmtWrite,t)) :
    LogInputs t.mem ∧ Caller.Held t.mem ∧ LogFlags t.mem := by
  have before := space.before p bound args.contents
  obtain ⟨u,exec,out⟩ := Allocation.fromCaller p bound args.stack args.gp args.harts before
  have src := out.source space args.fixed args.regions
  obtain ⟨v,log,pair,saved,flags⟩ := pairAtLog p.layout out.link out.stack out.gp src
  obtain rfl := (Prod.mk.inj (Option.some.inj (run.symm.trans (Replay.Program.chain exec log)))).2
  exact ⟨pair,⟨_,saved⟩,flags⟩

end M0.Runtime.Metadata
