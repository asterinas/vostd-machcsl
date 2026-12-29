import M0.Runtime.Allocation.LogGuard


/-! At the allocator return, use the now-published early information
to invoke the linked command-line callback. Its two input words are
read at their actual addresses and may carry arbitrary values. -/

namespace M0.Runtime.Allocation.Log
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report M0.Rust.PostFdt

set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

open M0.Logger.Command

def command (r : RegMap) (a n : PAddr) :=
  let s := arguments r a n
  Logger.parsed ((s.set 1 (PcRel.upper Logger.callPC KA.commandLine)).set 1 Logger.afterCall)

variable {b : BootConfig} {m : Memory} {r : RegMap}

theorem checkInfo {allowHigh : Bool} (p : Plan b allowHigh) (h : Word m earlyPA 1 2) (r : RegMap) :
    program.step b.ram acquiredPC ⟨Logger.Command.acquired r,m⟩ = some (argsPC,⟨checked r,m⟩) := by
  have eq : program.step b.ram acquiredPC ⟨Logger.Command.acquired r,m⟩ =
      (Act.run (rv_pc% KA.cmdSlow [21]) (rv_pc% KA.cmdSlow [22]) ⟨infoRegs (Logger.Command.acquired r),m⟩
        (.load .lb 10 11 0x70) b.ram).bind (suffixRun cmdSlow_at19 3 b.ram) := by kernel_rfl
  rw [eq, load (op := .lb) (r := infoRegs (Logger.Command.acquired r)) (d := 10) (rs := 11) (k := 0x70)
    (va := KA.earlyInfo + 0x3070) (a := earlyPA) (by rfl) (by rfl)
    (p.legal (KA.earlyInfo + 0x3070) 1) h (by decide), Option.bind_some]
  rfl

theorem parse {allowHigh : Bool} (p : Plan b allowHigh) (mem : Space b m) (h : Word m earlyPA 4 2) (r : RegMap) :
    ∃ a n, program.run b.ram acquiredPC ⟨Logger.Command.acquired r,m⟩ 3 = some (Logger.afterCall,⟨command r a n,m⟩) := by
  obtain ⟨a,ha⟩ := mem.bssWord (a := Report.info+0x3050) (n := 8)
  obtain ⟨n,hn⟩ := mem.bssWord (a := Report.info+0x3058) (n := 8)
  refine ⟨a,n, first (checkInfo p (byte mem.sep h) r) ?_⟩
  have eq : program.step b.ram (argsPC) ⟨checked r,m⟩ =
      (Act.run (argsPC) (rv_pc% KA.cmdSlow [26]) ⟨checked r,m⟩
        (.load .ld 10 11 0x50) b.ram).bind (suffixRun cmdSlow_at25 1 b.ram) := by kernel_rfl
  have rest : suffixRun cmdSlow_at25 1 b.ram ((rv_pc% KA.cmdSlow [26]),⟨(checked r).set 10 a,m⟩) =
      (Act.run (rv_pc% KA.cmdSlow [26]) (Logger.callPC) ⟨(checked r).set 10 a,m⟩
        (.load .ld 11 11 0x58) b.ram).bind (suffixRun cmdSlow_at25 2 b.ram) := by kernel_rfl
  rw [Replay.Program.run, eq, load (op := .ld) (r := checked r) (d := 10) (rs := 11) (k := 0x50)
    (va := KA.earlyInfo+0x3050) (a := Report.info+0x3050) (by rfl) (by rfl)
    (p.legal (KA.earlyInfo+0x3050) 8) ha (by decide), Option.bind_some]
  have finish : suffixRun cmdSlow_at25 1 b.ram ((rv_pc% KA.cmdSlow [26]),⟨(checked r).set 10 a,m⟩) =
      suffixRun cmdSlow_at25 2 b.ram (Logger.callPC,⟨((checked r).set 10 a).set 11 n,m⟩) := by
    rw [rest,load (op := .ld) (r := (checked r).set 10 a) (d := 11) (rs := 11) (k := 0x58)
      (va := KA.earlyInfo+0x3058) (a := Report.info+0x3058) (by rfl) (by rfl)
      (p.legal (KA.earlyInfo+0x3058) 8) hn (by decide), Option.bind_some]
    rfl
  change (suffixRun cmdSlow_at25 1 b.ram ((rv_pc% KA.cmdSlow [26]),⟨(checked r).set 10 a,m⟩)).bind _ = _
  rw [finish]
  rfl

end M0.Runtime.Allocation.Log
