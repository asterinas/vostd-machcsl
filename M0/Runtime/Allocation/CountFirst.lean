import M0.Code.Advance
import M0.Runtime.Allocation.CountIter

/-! Initialize the CPU-name and property keys for the first child.
An exhausted iterator after the expected number of accepted nodes
returns directly into the verified AP path. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def regPA := KA.highPA sp
def keys (r : RegMap) :=
  let a := ((r.set 8 0).set 21 (sp+0xf0)).set 22 (sp+0x160)
  let t := ((a.set 23 15).set 24 64).set 25 3
  let c := ((t.set 9 HartKeys.cpu.upper).set 9 key)
  let d := (c.set 18 HartKeys.deviceType.upper).set 18 device
  (d.set 10 HartKeys.regName.upper).set 10 regName

structure Traversal (b : BootConfig) (m : Memory) : Prop extends Held b m where
  work : Work m
  reg : Word m regPA 8 regName

variable {b : BootConfig} {r : RegMap} {m : Memory} {a : PAddr}

private theorem present {allowHigh : Bool} (p : Plan b allowHigh) (hs : r.get 2 = sp) (node : Word m childPA 8 a)
    (nz : a ≠ 0) :
    program.step b.ram firstPC ⟨r,m⟩ = some ((rv_pc% KA.processorCount [36]),⟨r.set 20 a,m⟩) := by
  have eq : program.step b.ram firstPC ⟨r,m⟩ =
      (Act.run firstPC (rv_next% firstPC [1]) ⟨r,m⟩
        (.load .ld 20 2 0xe0) b.ram).bind (suffixRun processorCount_at34 1 b.ram) := by kernel_rfl
  have rest : suffixRun processorCount_at34 1 b.ram ((rv_next% firstPC [1]),⟨r.set 20 a,m⟩) =
      (Act.run (rv_next% firstPC [1]) (rv_pc% KA.processorCount [36]) ⟨r.set 20 a,m⟩
        (.core (.simple (.branch .BEQ 20 0 0x190))) b.ram).bind (suffixRun processorCount_at34 2 b.ram) := by
    kernel_rfl
  have test : MachCSL.bcond .BEQ ((r.set 20 a).get 20) ((r.set 20 a).get 0) = false :=
    beq_eq_false_iff_ne.mpr nz
  rw [eq,load (op := .ld) (r := r) (d := 20) (rs := 2) (k := 0xe0)
    (va := sp+0xe0) (a := childPA) (by rw [hs]; rfl) (by rfl)
    (p.legal (sp+0xe0) 8) node (by decide),Option.bind_some]
  change suffixRun processorCount_at34 1 b.ram ((rv_next% firstPC [1]),⟨r.set 20 a,m⟩) = _
  rw [rest,branch (pc := (rv_next% firstPC [1])) (k := 0x190) test]
  rfl

private theorem setup {allowHigh : Bool} (p : Plan b allowHigh) (hs : r.get 2 = sp) (cell : Has m regPA 8) :
    program.step b.ram (rv_pc% KA.processorCount [36]) ⟨r,m⟩ =
      some (nodePC,⟨keys r,put regPA 8 regName m⟩) := by
  have eq : program.step b.ram (rv_pc% KA.processorCount [36]) ⟨r.set 2 sp,m⟩ =
      (Act.run (rv_pc% KA.processorCount [48]) (rv_pc% KA.processorCount [49]) ⟨keys (r.set 2 sp),m⟩
        (.store .sd 2 10 0) b.ram).bind (suffixRun processorCount_at36 13 b.ram) := by kernel_rfl
  rw [set_known _ _ _ hs] at eq
  have st : (keys r).get 2 = sp := hs
  rw [eq,store (op := .sd) (r := keys r) (rs := 2) (rt := 10) (k := 0)
    (va := sp) (a := regPA) (by rw [st]; rfl) (by rfl)
    (p.legal sp 8) cell,Option.bind_some]
  rfl

theorem firstChild {allowHigh : Bool} (p : Plan b allowHigh) (hs : r.get 2 = sp) (gp : bootGP r)
    (h : Held b m) (work : Work m) (node : Word m childPA 8 a) (nz : a ≠ 0) :
    let q := keys (r.set 20 a)
    let t := put regPA 8 regName m
    program.run b.ram firstPC ⟨r,m⟩ 2 = some (nodePC,⟨q,t⟩) ∧ Live q 0 ∧
      q.get 20 = a ∧ Traversal b t := by
  have cell : Has m regPA 8 := hasInside work (by unfold View.Interval.inside; decide +kernel)
  have trace := first (present p hs node nz)
    (first (k := 0) (setup p (r := r.set 20 a) hs cell) rfl)
  have shape := runShape trace
  refine ⟨trace,⟨hs,gp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,
    h.keep shape ?_,work.transport shape,same cell _⟩
  exact fun hv hi => other hv (Or.inl (Nat.le_trans (by decide +kernel) hi)) _

theorem exhausted (p : Plan b) (bound : metaStart b ≤ linearLimit)
    (h : Live r b.harts) (mem : Held b m) (node : Word m childPA 8 0) :
    ∃ out, program.run b.ram backPC ⟨r,m⟩ (2 + (blocks b + 1) + 1) =
      some (KA.frameMeta,out) ∧ AtMeta b m out ∧ Metadata.Source b out.mem ∧ Fixed b out.mem := by
  obtain ⟨step,live⟩ := nextChild p h node
  obtain ⟨t,run,post⟩ := fromCount p bound (s := ⟨r.set 20 0,m⟩) live.stack live.gp live.count mem
  exact ⟨t,first step run,post⟩

end M0.Runtime.Allocation.Processors
