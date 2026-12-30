import M0.Runtime.Kspace.Pool.LocalReturn.Link

/-! The local allocator returns an option. The caller sets s3 to one
and then uses the returned tag to select the payload or global fallback.
The incoming SP and every preserved value are caller parameters. -/
namespace M0.Runtime.Kspace.Pool.LocalReturn
open MachCSL M0.Early M0.Mapped Allocation Metadata Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def hitPC := rv_pc% KA.poolAlloc [131]
def target (success : Bool) := if success then hitPC else Miss.Return.exitPC
def call (success : Bool) := sites success ++ Miss.Return.test

structure Returned (success : Bool) (s : State) (r : RegMap) (t : State) : Prop where
  a0 : t.regs.get 10 = if success then 1 else 0
  a1 : t.regs.get 11 = s.regs.get 19
  s3 : t.regs.get 19 = 1
  gp : t.regs.get 3 = s.regs.get 3
  regs : ∀ k ∈ [1,2,8,9,18,20,21,22,23,24,25,26,27], t.regs.get k = r.get k
  mem : t.mem = s.mem

theorem branch (success : Bool) (q : RegMap) (m : Memory)
    (tag : q.get 10 = if success then 1 else 0) :
    Early.run Order.returnPC ⟨q,m⟩ Miss.Return.test imageBank =
      some (target success,⟨q.set 19 1,m⟩) := by
  have check : Early.run Order.returnPC ⟨q.set 10 (if success then 1 else 0),m⟩ Miss.Return.test imageBank =
      some (target success,⟨(q.set 10 (if success then 1 else 0)).set 19 1,m⟩) := by cases success <;> kernel_rfl
  rwa [set_known q _ _ tag] at check

variable {s : State} {r : RegMap}

theorem caller (success : Bool) (h : Ready s r) (ret : r.get 1 = Order.returnPC) :
    ∃ t, Early.run (entry success) s (call success) imageBank = some (target success,t) ∧
      Returned success s r t := by
  obtain ⟨t,steps,old⟩ := execute success h
  rw [ret,show jumpPc Order.returnPC = Order.returnPC by decide +kernel] at steps
  have done := branch success t.regs t.mem old.a0
  refine ⟨_,run_chain steps done,old.a0,old.a1,rfl,old.gp,?_,old.mem⟩
  intro k hk
  have present : ∀ i ∈ ([1,2,8,9,18,20,21,22,23,24,25,26,27] : List (BitVec 5)),
      i ≠ 19 ∧ i ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27] := by decide +kernel
  obtain ⟨ne,mem⟩ := present k hk
  refine Eq.trans ?_ (old.regs k mem)
  simp only [RegMap.get,RegMap.set,ite_eq_right ne]

theorem returnToPool [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (success : Bool) (h : Ready s r) (ret : r.get 1 = Order.returnPC) :
    ∃ t, Binary.path phys K cpu cfg (entry success) (s.own cpu) (code (call success))
      (target success) (t.own cpu) ∧ Returned success s r t := by
  obtain ⟨t,steps,done⟩ := caller success h ret
  exact ⟨t,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ steps,done⟩

end M0.Runtime.Kspace.Pool.LocalReturn
