import M0.Runtime.Format.Preserve
import Batteries.Tactic.OpenPrivate

/-! Recover the nested format string and its argument array at the first
call, for every input satisfying the geometry checks. Use the existing
metadata scan conditions and transfer the two live words through the
serial lock and the simulation to the complete memory. -/
namespace M0.Runtime.Metadata
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Rust.PostFdt Report Geometry
open private M0.Runtime.Geometry.Scan.pick M0.Runtime.Geometry.Scan.justified
  from M0.Runtime.Geometry.Scan
open private M0.Runtime.Metadata.post M0.Runtime.Metadata.symbolic
  M0.Runtime.Metadata.result from M0.Runtime.Metadata.Scan

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

def message := KA.frameMeta + 0x10c + 0x15000 + 0x756
def argArray := FrameMeta.metaSP + 0x38

def Pair (m : Memory) : Prop :=
  Word m (metaPA + 0x68) 8 message ∧ Word m (metaPA + 0x70) 8 argArray

private def withPair (l : RegionLayout) (vs : Bytes) (s : State) : Prop :=
  if decide (Word s.mem (metaPA + 0x68) 8 message) &&
      decide (Word s.mem (metaPA + 0x70) 8 argArray) then M0.Runtime.Metadata.post l vs s else False

private theorem extra (l : RegionLayout) (r : RegMap) (xs ys vs : Bytes) :
    let s : State := ⟨((r.set 3 KA.cpuLocal).set 1 (KA.ostdInit + 0xf6)).set 2 KernelInit.linked.second,
        work xs ys (Allocator.seedFor l.regions vs)⟩
    Conditions.obligations M0.Runtime.Geometry.Scan.pick FrameMeta.csrPC (withPair l vs)
      KA.frameMeta s FrameMeta.program =
    Conditions.obligations M0.Runtime.Geometry.Scan.pick FrameMeta.csrPC (M0.Runtime.Metadata.post l vs)
      KA.frameMeta s FrameMeta.program := by
  dsimp only
  kernel_rfl

variable {b : BootConfig} {r : RegMap} {m : Memory} {s t : State} {vs : Bytes}

private theorem scanPair (valid : (layoutFor b).Valid) (r : RegMap) (xs ys : Bytes)
    (link : r.get 1 = KA.ostdInit + 0xf6) (sp : r.get 2 = KernelInit.linked.second)
    (gp : bootGP r) (hv : encodes (Early.slice vs 0x38) (layoutFor b).regions) :
    ∃ t, program.run b.ram KA.frameMeta ⟨r,work xs ys vs⟩ 53 = some (FrameMeta.csrPC,t) ∧
      Ready t.regs ∧ t.regs.get 18 = b.limit ∧ Pair t.mem ∧ ∃ x y, t.mem = work x y vs := by
  have h := (extra (layoutFor b) r xs ys vs).trans (M0.Runtime.Metadata.symbolic (layoutFor b) r xs ys vs)
  obtain ⟨t,run,done⟩ := Conditions.sound
    (Eq.mpr h (M0.Runtime.Geometry.Scan.justified valid _))
  rw [set_known r _ _ gp,set_known r _ _ link,set_known r _ _ sp,Allocator.seedFor_eq _ _ hv] at run
  unfold withPair at done
  split at done
  · rename_i ok
    obtain ⟨ready,hi,_,mem⟩ := M0.Runtime.Metadata.result done hv
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨t,scanRoute (backing valid _ _ _) run,ready,hi,ok,mem⟩
  contradiction

private theorem pairAtLog (valid : (layoutFor b).Valid) (link : r.get 1 = KA.ostdInit + 0xf6)
    (sp : r.get 2 = KernelInit.linked.second) (gp : bootGP r) (source : Source b m) :
    ∃ t, program.run b.ram KA.frameMeta ⟨r,m⟩ 57 = some (KA.fmtWrite,t) ∧ Pair t.mem := by
  obtain ⟨xs,ys,vs,rel,hv⟩ := source.small
  obtain ⟨⟨q,u⟩,exec,ready,hi,pair,x,y,mem⟩ := scanPair valid r xs ys link sp gp hv
  change u = work x y vs at mem
  subst u
  obtain ⟨ha,hs,hg⟩ := ready
  obtain ⟨final,_⟩ := logCall b q (work x y vs) ha hs hg hi serial
  have locked : Pair (acquire (work x y vs)) :=
    ⟨Allocation.other pair.1 (by decide +kernel) _,Allocation.other pair.2 (by decide +kernel) _⟩
  have start : View.simulation.holds ⟨r,work xs ys vs⟩ ⟨r,m⟩ := ⟨rfl,rel⟩
  obtain ⟨v,run,related⟩ := View.simulation.run start (Replay.Program.chain exec final)
  exact ⟨v,run,View.simulation.word related.2 locked.1,View.simulation.word related.2 locked.2⟩

theorem pairAtFormat (p : Allocation.Plan b) (bound : metaStart b ≤ Allocation.linearLimit)
    (space : Allocation.Space b s.mem) (args : Arguments b s)
    (run : program.run b.ram Allocation.invoke s (suffixBlocks b) = some (KA.fmtWrite,t)) :
    Pair t.mem := by
  have before := space.before p bound args.contents
  obtain ⟨u,exec,out⟩ := Allocation.fromCaller p bound args.stack args.gp args.harts before
  have src := out.source space args.fixed args.regions
  obtain ⟨v,log,pair⟩ := pairAtLog p.layout out.link out.stack out.gp src
  obtain rfl := (Prod.mk.inj (Option.some.inj (run.symm.trans (Replay.Program.chain exec log)))).2
  exact pair

end M0.Runtime.Metadata
