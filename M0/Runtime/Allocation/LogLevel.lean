import M0.Code.Advance
import M0.Runtime.Allocation.LogRelease
import M0.Runtime.Init.Logger.Setup

/-! The command-line result becomes the runtime log level. The static
read-only lookup maps level eight to maximum level five. -/

namespace M0.Runtime.Allocation.Log
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

def lookup := KA.highPA Logger.lookupVA
def levels (m : Memory) := put Logger.maxPA 8 5 (put Logger.logPA 1 8 m)

variable {b : BootConfig} {m : Memory} {r : RegMap}

private theorem level {allowHigh : Bool} (p : Plan b allowHigh) (h : Has m Logger.logPA 1)
    (byte : Word m (Logger.Command.pa+3) 1 8) (ptr : r.get 10 = KA.cmdOnce+1) :
    program.step b.ram Logger.levelPC ⟨r,m⟩ =
      suffixRun ostdInit_at15 5 b.ram (Logger.lookupPC,⟨Logger.beforeLevel (r.set 10 8),
        put Logger.logPA 1 8 m⟩) := by
  have head : program.step b.ram Logger.levelPC ⟨r,m⟩ =
      (Act.run Logger.levelPC Logger.setupPC ⟨r,m⟩
        (.load .lbu 10 10 2) b.ram).bind (suffixRun ostdInit_at15 1 b.ram) := by kernel_rfl
  have pre (q : RegMap) : suffixRun ostdInit_at15 1 b.ram (Logger.setupPC,⟨q,m⟩) =
      suffixRun ostdInit_at15 4 b.ram (Logger.storePC,⟨Logger.beforeLevel q,m⟩) := by kernel_rfl
  have eq (q : RegMap) : suffixRun ostdInit_at15 4 b.ram (Logger.storePC,⟨q,m⟩) =
      (Act.run Logger.storePC Logger.lookupPC ⟨q,m⟩
        (.store .sb 12 10 (PcRel.lo12 Logger.logPC KA.logLevel)) b.ram).bind (suffixRun ostdInit_at15 5 b.ram) := by kernel_rfl
  rw [head,load (op := .lbu) (r := r) (d := 10) (rs := 10) (k := 2)
    (va := KA.cmdOnce+3) (a := Logger.Command.pa+3) (by rw [ptr]; rfl) rfl
    (p.legal (KA.cmdOnce+3) 1) byte (by decide),Option.bind_some]
  change suffixRun ostdInit_at15 1 b.ram (Logger.setupPC,⟨r.set 10 8,m⟩) = _
  have dest : (Logger.beforeLevel (r.set 10 8)).get 12 +
      BitVec.signExtend 64 (PcRel.lo12 Logger.logPC KA.logLevel) = KA.logLevel := by
    change PcRel.upper Logger.logPC KA.logLevel + _ = _
    decide +kernel
  rw [pre,eq,store (op := .sb) (r := Logger.beforeLevel (r.set 10 8)) (rs := 12) (rt := 10)
      (k := PcRel.lo12 Logger.logPC KA.logLevel)
      (va := KA.logLevel) (a := Logger.logPA) dest rfl (p.legal KA.logLevel 1) h,Option.bind_some]
  exact congrArg (fun v => suffixRun ostdInit_at15 5 b.ram (Logger.lookupPC,
    ⟨Logger.beforeLevel (r.set 10 8),put Logger.logPA 1 v m⟩))
    (show Store.sb.value ((Logger.beforeLevel (r.set 10 8)).get 10) = 8 by kernel_rfl)

private theorem find {allowHigh : Bool} (p : Plan b allowHigh) (h : Word m lookup 1 5) (r : RegMap) :
    suffixRun ostdInit_at15 5 b.ram (Logger.lookupPC,⟨Logger.beforeLevel (r.set 10 8),m⟩) =
      suffixRun ostdInit_at15 7 b.ram (Logger.maxPC,⟨(Logger.atLookup (r.set 10 8)).set 10 5,m⟩) := by
  have eq : suffixRun ostdInit_at15 5 b.ram (Logger.lookupPC,⟨Logger.beforeLevel (r.set 10 8),m⟩) =
      (Act.run (rv_next% Logger.lookupPC [1]) Logger.maxPC ⟨Logger.atLookup (r.set 10 8),m⟩
        (.load .lbu 10 10 0) b.ram).bind (suffixRun ostdInit_at15 7 b.ram) := by kernel_rfl
  rw [eq,load (op := .lbu) (r := Logger.atLookup (r.set 10 8)) (d := 10) (rs := 10) (k := 0)
    (va := Logger.lookupVA) (a := lookup) rfl rfl
    (p.legal Logger.lookupVA 1) h (by decide),Option.bind_some]
  exact congrArg (fun v => suffixRun ostdInit_at15 7 b.ram (Logger.maxPC,
    ⟨(Logger.atLookup (r.set 10 8)).set 10 v,m⟩)) (show Load.lbu.extend 5 = 5 by kernel_rfl)

private theorem maximum {allowHigh : Bool} (p : Plan b allowHigh) (h : Has m Logger.maxPA 8) (r : RegMap) :
    suffixRun ostdInit_at15 7 b.ram (Logger.maxPC,⟨(Logger.atLookup r).set 10 5,m⟩) =
      suffixRun ostdInit_at15 9 b.ram (Logger.objectPC,⟨Logger.atMax r,put Logger.maxPA 8 5 m⟩) := by
  have pre : suffixRun ostdInit_at15 7 b.ram (Logger.maxPC,⟨(Logger.atLookup r).set 10 5,m⟩) =
      suffixRun ostdInit_at15 8 b.ram ((rv_next% Logger.maxPC [1]),⟨Logger.atMax r,m⟩) := by kernel_rfl
  have eq (q : RegMap) : suffixRun ostdInit_at15 8 b.ram ((rv_next% Logger.maxPC [1]),⟨q,m⟩) =
      (Act.run (rv_next% Logger.maxPC [1]) Logger.objectPC ⟨q,m⟩
        (.store .sd 11 10 (PcRel.lo12 Logger.maxPC KA.maxLogLevel)) b.ram).bind (suffixRun ostdInit_at15 9 b.ram) := by kernel_rfl
  have dest : (Logger.atMax r).get 11 +
      BitVec.signExtend 64 (PcRel.lo12 Logger.maxPC KA.maxLogLevel) = KA.maxLogLevel := by
    change PcRel.upper Logger.maxPC KA.maxLogLevel + _ = _
    decide +kernel
  rw [pre,eq,store (op := .sd) (r := Logger.atMax r) (rs := 11) (rt := 10)
    (k := PcRel.lo12 Logger.maxPC KA.maxLogLevel)
    (va := KA.maxLogLevel) (a := Logger.maxPA) dest rfl (p.legal KA.maxLogLevel 8) h,Option.bind_some]
  exact congrArg (fun v => suffixRun ostdInit_at15 9 b.ram (Logger.objectPC,
    ⟨Logger.atMax r,put Logger.maxPA 8 v m⟩))
    (show Store.sd.value ((Logger.atMax r).get 10) = 5 by kernel_rfl)

theorem setup {allowHigh : Bool} (p : Plan b allowHigh) (levelCell : Has m Logger.logPA 1)
    (maxCell : Has m Logger.maxPA 8) (sample : Word m lookup 1 5)
    (byte : Word m (Logger.Command.pa+3) 1 8) (ptr : r.get 10 = KA.cmdOnce+1) :
    program.run b.ram Logger.levelPC ⟨r,m⟩ 2 =
      some (Logger.enterPC,⟨Logger.ready (r.set 10 8),levels m⟩) := by
  have read : Word (put Logger.logPA 1 8 m) lookup 1 5 := other sample (by decide +kernel) _
  rw [Replay.Program.run,level p levelCell byte ptr,find p read,maximum p (maxCell.put _ _ _)]
  have finish (q : RegMap) (u : Memory) :
      suffixRun ostdInit_at15 9 b.ram (Logger.objectPC,⟨Logger.atMax q,u⟩) =
        some (KA.setLogger,⟨Logger.beforeLogger q,u⟩) := by kernel_rfl
  have head (q : RegMap) (u : Memory) : program.run b.ram KA.setLogger ⟨Logger.beforeLogger q,u⟩ 1 =
      some (Logger.enterPC,⟨Logger.ready q,u⟩) := by kernel_rfl
  rw [finish]
  exact head _ _

end M0.Runtime.Allocation.Log
