import M0.Runtime.Allocation.Spill.Link
import M0.Code.SpillImage
import M0.Layout.AddressPair
import M0.Boot.Call

/-! Both unsuccessful AP allocations return None. The two callers
load different source locations before entering core::option::unwrap_failed.
The contract ends at the handler entry and makes no claim about panic. -/
namespace M0.Runtime.Allocation.Spill
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Runtime.Report

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

inductive Demand
  | table
  | page

def Demand.link : Demand → PAddr
  | .table => tableLink
  | .page => pageLink

def Demand.failure : Demand → PAddr
  | .table => (rv_pc% KA.copyBsp [122])
  | .page => (rv_pc% KA.copyBsp [96])

/-- Decode the panic location and call from the linked rows. The jump
proof checks both calls against the same ELF handler symbol. -/
def Demand.source : Demand → AddressPair.Pair
  | .page => ⟨rv_row% KA.spillSnapshot [Demand.page.failure],
              rv_row% KA.spillSnapshot [(rv_pc% KA.copyBsp [97])]⟩
  | .table => ⟨rv_row% KA.spillSnapshot [Demand.table.failure],
               rv_row% KA.spillSnapshot [(rv_pc% KA.copyBsp [123])]⟩

def Demand.call : Demand → Call.Pair
  | .page => ⟨rv_row% KA.spillSnapshot [(rv_pc% KA.copyBsp [98])],
              rv_row% KA.spillSnapshot [(rv_pc% KA.copyBsp [99])]⟩
  | .table => ⟨rv_row% KA.spillSnapshot [(rv_pc% KA.copyBsp [124])],
               rv_row% KA.spillSnapshot [(rv_pc% KA.copyBsp [125])]⟩

def Demand.location (d : Demand) := AddressPair.target d.source d.failure

def unwrapPC := KA.unwrapFailed

def Demand.sites : Demand → List Site
  | .page => rv_sites% KA.spillSnapshot [Demand.page.failure,(rv_pc% KA.copyBsp [100])]
  | .table => rv_sites% KA.spillSnapshot [Demand.table.failure,(rv_pc% KA.copyBsp [126])]

def failureSites := Demand.page.sites ++ Demand.table.sites

def Demand.guard : Demand → RegMap → RegMap
  | .page,r => r.set 10 0
  | .table,r => r.set 12 1

def Demand.handler (d : Demand) (r : RegMap) : RegMap :=
  let s := ((d.guard r).set 10 (AddressPair.intermediate d.source d.failure)).set 10 d.location
  (s.set 1 (Call.intermediate d.call (d.failure + 8))).set 1 (d.failure + 16)

variable {r : RegMap} {m : Memory} {a : Pools.Arena} {lo hi n : PAddr}

theorem Demand.reject (d : Demand) (bank : RamBank) (m : Memory) (zero : r.get 10 = 0) :
    program.step bank d.link ⟨r,m⟩ = some (d.failure,⟨d.guard r,m⟩) := by
  have eq : program.step bank d.link ⟨r.set 10 0,m⟩ =
      some (d.failure,⟨d.guard (r.set 10 0),m⟩) := by cases d <;> kernel_rfl
  rw [set_known _ _ _ zero] at eq
  exact eq

theorem Demand.jump (d : Demand) (bank : RamBank) (r : RegMap) (m : Memory) :
    Early.run d.failure ⟨d.guard r,m⟩ d.sites bank = some (unwrapPC,⟨d.handler r,m⟩) := by
  cases d <;> kernel_rfl

structure Exhausted (a : Pools.Arena) (lo hi n : PAddr) : Prop where
  low : 4096 ≤ lo.toNat
  req : PageArgs lo n
  aligned : hi.toNat % 4096 = 0
  short : a.lowLimit.toNat < lo.toNat + n.toNat
  noHigh : a.highLimit.toNat < hi.toNat + n.toNat

/-- The table, any already completed copies, the Once publication and
both cursor fields are untouched by the failed request and its caller. -/
theorem exhausted (d : Demand) (p : imageBank.Within a.ram) (short : Exhausted a lo hi n)
    (h : Fields a m lo 0 hi) (sp : r.get 2 = callerSP) (ra : r.get 1 = d.link)
    (align : r.get 10 = 4096) (amount : r.get 11 = n) :
    let out := Fallback.failedMem apFrame m d.link
    ∃ (k : Nat) (t : RegMap), 14 ≤ k ∧ k ≤ 17 ∧
      program.run a.ram KA.earlyAlloc ⟨r,m⟩ k = some (d.failure,⟨d.guard t,out⟩) ∧
      Early.run d.failure ⟨d.guard t,out⟩ d.sites a.ram =
        some (unwrapPC,⟨d.handler t,out⟩) ∧
      t.get 2 = callerSP ∧ t.get 3 = r.get 3 ∧ Fields a out lo 0 hi := by
  have call := allocatePages p short.low short.req short.aligned h sp align amount
  rw [Pools.Cursors.stepFail short.short short.noHigh] at call
  obtain ⟨k,⟨t,w⟩,sm,big,run,reply,writes,fields⟩ := call
  change w = Fallback.failedMem apFrame m (r.get 1) at writes
  rw [ra] at writes
  subst w
  have ret : jumpPc (r.get 1) = d.link := by rw [ra]; cases d <;> decide +kernel
  rw [ret] at run
  obtain ⟨_,stack,gp,_,zero⟩ := reply
  exact ⟨k+1,t,by omega,by omega,transfer run (first (k := 0) (d.reject _ _ zero) rfl),
    d.jump _ _ _,stack.trans sp,gp,fields⟩

def Demand.entry : Demand → PAddr
  | .table => (rv_pc% KA.copyBsp [28])
  | .page => loopPC

def Demand.size (d : Demand) (b : BootConfig) : PAddr :=
  match d with
  | .table => tableSize b
  | .page => 4096

def Demand.ready (d : Demand) (b : BootConfig) (r : RegMap) : Prop :=
  match d with
  | .table => r.get 2 = callerSP ∧ r.get 18 = tableSize b
  | .page => ∃ j, LoopRegs b j r

variable {d : Demand} {b : BootConfig}

theorem Demand.beginCall (ready : d.ready b r) (m : Memory) :
    ∃ s : RegMap, program.step b.ram d.entry ⟨r,m⟩ = some (KA.earlyAlloc,⟨s,m⟩) ∧
      s.get 2 = callerSP ∧ s.get 3 = r.get 3 ∧ s.get 1 = d.link ∧
      s.get 10 = 4096 ∧ s.get 11 = d.size b := by
  cases d with
  | table => exact ⟨_,callTable _ _ _,ready.1,rfl,rfl,rfl,ready.2⟩
  | page =>
    obtain ⟨_,regs⟩ := ready
    exact ⟨_,Allocation.issue regs _,regs.sp,rfl,rfl,rfl,rfl⟩

structure Rejected (d : Demand) (a : Pools.Arena) (lo hi : PAddr) (s t : State) : Prop where
  handler : t.regs.get 1 = d.failure + 16
  stack : t.regs.get 2 = callerSP
  gp : t.regs.get 3 = s.regs.get 3
  location : t.regs.get 10 = d.location
  writes : t.mem = Fallback.failedMem apFrame s.mem d.link
  fields : Fields a t.mem lo 0 hi

theorem rejected {s : State} (bank : a.ram = b.ram) (img : imageBank.Within b.ram)
    (ready : d.ready b s.regs) (h : Fields a s.mem lo 0 hi)
    (short : Exhausted a lo hi (d.size b)) :
    ∃ (k : Nat) (t out : State), program.run b.ram d.entry s k = some (d.failure,t) ∧
      Early.run d.failure t d.sites b.ram = some (unwrapPC,out) ∧ Rejected d a lo hi s out := by
  obtain ⟨r,start,sp,gp,link,align,size⟩ := Demand.beginCall ready s.mem
  obtain ⟨k,q,_,_,run,jump,stack,saved,fields⟩ :=
    exhausted d (bank.symm ▸ img) short h sp link align size
  rw [bank] at run jump
  refine ⟨k+1,_,_,first start run,jump,rfl,?_,?_,rfl,rfl,fields⟩
  · cases d <;> exact stack
  cases d <;> exact saved.trans gp

open Iris Iris.BI Iris.ProofMode
variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def failureContract (cpu : CPU) (d : Demand) (a : Pools.Arena) (lo hi : PAddr)
    (s : State) : Binary.Contract GF where
  entry := d.entry
  exitPC := unwrapPC
  code := program.rows ++ Early.code failureSites
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Rejected d a lo hi s t⌝ ∗ t.own cpu

theorem failureValid [BootWindow] {s : State} (cpu : CPU) {cfg : MConf}
    (hc : Config (GF := GF) cfg) (within : b.ram.Within machine.ram)
    (bank : a.ram = b.ram) (img : imageBank.Within b.ram) (ready : d.ready b s.regs)
    (h : Fields a s.mem lo 0 hi) (short : Exhausted a lo hi (d.size b)) :
    (failureContract (GF := GF) cpu d a lo hi s).Valid phys (T cpu) cpu cfg := by
  obtain ⟨_,_,out,run,jump,post⟩ := rejected bank img ready h short
  have head := program.sound cpu hc within run
  have tail := Early.run_pathIn within cpu cfg hc _ _ _ _ _ jump
  have included : d.sites ⊆ failureSites := by
    cases d
    · exact fun _ m => List.mem_append_right _ m
    exact fun _ m => List.mem_append_left _ m
  have path := head.append (Replay.Program.embed (ys := Early.code failureSites) tail
    (fun _ m => List.map_subset (fun i : Site => (i.pc,i.row)) included m))
  unfold Binary.Contract.Valid
  dsimp only [failureContract]
  apply Binary.path.consequence path
  · iintro H; iexact H
  iintro H
  iexists out
  iframe H
  ipureintro
  exact post

end M0.Runtime.Allocation.Spill
