import M0.Runtime.Metadata.Scan
import M0.Runtime.Metadata.Output

/-! The two extrema passes and serial lock, expressed in the same
program and under the same memory partition as runtime boot. -/
namespace M0.Runtime.Metadata
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize M0.Rust.PostFdt Report

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

def untouched (a : PAddr) (n : Nat) := ∀ p ∈ footprint, p.apart ⟨a.toNat,n⟩

instance (a : PAddr) (n : Nat) : Decidable (untouched a n) := by
  unfold untouched
  infer_instance

def Retains (m t : Memory) := ∀ {a : PAddr} {n : Nat} {x : BitVec (8*n)},
    Word m a n x → untouched a n → Word t a n x

structure End (b : BootConfig) (s : State) : Prop where
  args : FrameMeta.arguments s.regs b
  stack : Report.Stack b s.mem
  early : Word s.mem earlyPA 4 2
  serial : Word s.mem Rust.serialPA 4 0x102
  regions : Report.Regions b s.mem

variable {b : BootConfig} {r : RegMap} {m : Memory} {s t : State}

theorem End.simulate (R : Simulation) (rel : R.holds s t) (h : End b s) : End b t := by
  refine ⟨?_,R.stack rel.2 h.stack,R.word rel.2 h.early,R.word rel.2 h.serial,
    R.regions rel.2 h.regions⟩
  rw [← rel.1]
  exact h.args

theorem finish (valid : (layoutFor b).Valid) (link : r.get 1 = (rv_pc% KA.ostdInit [69]))
    (sp : r.get 2 = KernelInit.linked.second) (gp : bootGP r) (source : Source b m) :
    ∃ t, program.run b.ram KA.frameMeta ⟨r,m⟩ 57 = some (KA.fmtWrite,t) ∧
      End b t ∧ Retains m t.mem := by
  obtain ⟨xs,ys,vs,rel,hv⟩ := source.small
  obtain ⟨mid,exec,ready,hi,stack,_,x,y,mem⟩ := scan valid r xs ys link sp gp hv
  obtain ⟨q,u⟩ := mid
  change u = work x y vs at mem
  subst u
  obtain ⟨ha,hs,hg⟩ := ready
  obtain ⟨final,harg⟩ := logCall b q (work x y vs) ha hs hg hi serial
  have post : End b ⟨FrameMeta.fmtRegs q,acquire (work x y vs)⟩ :=
    ⟨harg,lockedStack stack,live,serialLocked,lockedRegions hv⟩
  have start : View.simulation.holds ⟨r,work xs ys vs⟩ ⟨r,m⟩ := ⟨rfl,rel⟩
  obtain ⟨v,run,related,frame,_⟩ := View.run start (Replay.Program.chain exec final)
  refine ⟨v,run,End.simulate View.simulation related post,?_⟩
  intro a n w old free
  apply frame _ old
  change View.outside (work xs ys vs) a n
  unfold View.outside
  rw [sameArea]
  exact free

end M0.Runtime.Metadata
