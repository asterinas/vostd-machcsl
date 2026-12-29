import M0.Runtime.Allocation.LogLevel

/-! The logger lock starts uninitialized. The linked LR/SC loop acquires
it, then two stores publish the object and vtable before the release. -/

namespace M0.Runtime.Allocation.Log
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def objectA (m : Memory) := put Logger.objectPA 8 Logger.object m
def objectB (m : Memory) := put (Logger.objectPA + 8) 8 Logger.vtable (objectA m)
def installed (m : Memory) :=
  put Logger.statePA 8 2 (objectB (put Logger.statePA 8 1 (levels m)))

def taken (r : RegMap) := (Logger.acquired (Logger.ready r)).set 13 1
def publishing (r : RegMap) :=
  (((taken r).set 14 (PcRel.upper (rv_pc% KA.setLogger [9]) KA.logObject)).set 15 2).set 14 KA.logObject
def result (r : RegMap) := (publishing r).set 10 0

variable {b : BootConfig} {m : Memory}

theorem acquire (bank : RamBank) (h : Word m Logger.statePA 8 0) (r : RegMap) :
    program.run bank Logger.enterPC ⟨Logger.ready r,m⟩ 2 =
      some ((rv_pc% KA.setLogger [9]),⟨taken r,put Logger.statePA 8 1 m⟩) := by
  have eq : program.step bank Logger.enterPC ⟨Logger.ready r,m⟩ =
      (access Logger.statePA 8 (some 1) m).bind fun q =>
        if q.1 == 0 then some (Logger.storesPC, ⟨Logger.acquired (Logger.ready r),q.2⟩)
        else none := by kernel_rfl
  rw [Replay.Program.run,eq,write_ok h]
  rfl

private theorem object {allowHigh : Bool} (p : Plan b allowHigh) (h : Has m Logger.objectPA 8) (r : RegMap) :
    program.step b.ram (rv_pc% KA.setLogger [9]) ⟨taken r,m⟩ =
      suffixRun setLogger_at9 4 b.ram ((rv_pc% KA.setLogger [13]),⟨publishing r,objectA m⟩) := by
  have eq : program.step b.ram (rv_pc% KA.setLogger [9]) ⟨taken r,m⟩ =
      (Act.run (rv_pc% KA.setLogger [12]) (rv_pc% KA.setLogger [13]) ⟨publishing r,m⟩
        (.store .sd 14 10 0) b.ram).bind (suffixRun setLogger_at9 4 b.ram) := by kernel_rfl
  rw [eq,store (op := .sd) (r := publishing r) (rs := 14) (rt := 10) (k := 0)
    (va := KA.logObject) (a := Logger.objectPA) (by rfl) (by rfl)
    (p.legal KA.logObject 8) h,Option.bind_some]
  rfl

private theorem vtable {allowHigh : Bool} (p : Plan b allowHigh) (h : Has m (Logger.objectPA+8) 8) (r : RegMap) :
    suffixRun setLogger_at9 4 b.ram ((rv_pc% KA.setLogger [13]),⟨publishing r,objectA m⟩) =
      suffixRun setLogger_at9 5 b.ram ((rv_pc% KA.setLogger [14]),⟨publishing r,objectB m⟩) := by
  have eq : suffixRun setLogger_at9 4 b.ram ((rv_pc% KA.setLogger [13]),⟨publishing r,objectA m⟩) =
      (Act.run (rv_pc% KA.setLogger [13]) (rv_pc% KA.setLogger [14]) ⟨publishing r,objectA m⟩
        (.store .sd 14 11 8) b.ram).bind (suffixRun setLogger_at9 5 b.ram) := by kernel_rfl
  rw [eq,store (op := .sd) (m := objectA m) (r := publishing r) (rs := 14) (rt := 11) (k := 8)
    (va := KA.logObject+8) (a := Logger.objectPA+8) (by rfl) (by rfl)
    (p.legal (KA.logObject+8) 8) (h.put _ _ _),Option.bind_some]
  rfl

private theorem unlock {allowHigh : Bool} (p : Plan b allowHigh) (h : Has m Logger.statePA 8) (r : RegMap) :
    suffixRun setLogger_at9 5 b.ram ((rv_pc% KA.setLogger [14]),⟨publishing r,m⟩) =
      some (Logger.retPC,⟨result r,put Logger.statePA 8 2 m⟩) := by
  have eq : suffixRun setLogger_at9 5 b.ram ((rv_pc% KA.setLogger [14]),⟨publishing r,m⟩) =
      (Act.run (rv_pc% KA.setLogger [15]) (rv_pc% KA.setLogger [16]) ⟨publishing r,m⟩
        (.store .sd 12 15 0) b.ram).bind (suffixRun setLogger_at9 7 b.ram) := by kernel_rfl
  rw [eq,store (op := .sd) (r := publishing r) (rs := 12) (rt := 15) (k := 0)
    (va := KA.logState) (a := Logger.statePA) (by rfl) (by rfl)
    (p.legal KA.logState 8) h,Option.bind_some]
  have finish (u : Memory) : suffixRun setLogger_at9 7 b.ram ((rv_pc% KA.setLogger [16]),⟨publishing r,u⟩) =
      some (Logger.retPC,⟨result r,u⟩) := by kernel_rfl
  exact finish _

theorem publish {allowHigh : Bool} (p : Plan b allowHigh) (h : Word m Logger.statePA 8 0)
    (obj : Has m Logger.objectPA 8) (vt : Has m (Logger.objectPA+8) 8) (r : RegMap) :
    program.run b.ram Logger.enterPC ⟨Logger.ready r,m⟩ 3 =
      some (Logger.retPC,⟨result r,put Logger.statePA 8 2 (objectB (put Logger.statePA 8 1 m))⟩) := by
  have cell : Has m Logger.statePA 8 := ⟨_,h⟩
  refine transfer (acquire _ h r) (first (k := 0) ?_ rfl)
  rw [object p (obj.put _ _ _), vtable p (vt.put _ _ _)]
  exact unlock p (((cell.put _ _ _).put _ _ _).put _ _ _) r

end M0.Runtime.Allocation.Log
