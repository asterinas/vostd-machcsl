import M0.Runtime.Format.Pad

/-! Enter the SBI debug console implementation selected by the OSTD
writer. The first request is for the ASCII byte I. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

def request (r : RegMap) :=
  let t := (((writerRegs (padInput r)).set 13 infoText).set 10 0x44424000).set 12 (infoText+4)
  ((t.set 17 0x4442434e).set 16 2).set 10 0x49

def buffer (r : RegMap) (st : Bytes) := pushed (padInput r) (spill r st)

def requestGoal (n : Nat) : Goal :=
  ⟨n+2,requestPC,fun t => decide (t.regs.get 10 = 0x49 ∧ t.regs.get 16 = 2 ∧
    t.regs.get 17 = 0x4442434e ∧ t.regs.get 13 = infoText ∧ t.regs.get 12 = infoText+4 ∧
    t.regs.get 2 = localSP ∧ t.regs.get 1 = KA.fmtWrite+0x5c)⟩

variable {img : Image} {r : RegMap} {st : Bytes} {rest : Memory} {b : BootConfig}

theorem request_observed (n : Nat) (r : RegMap) (xs : Bytes) (m : Memory) :
    (requestGoal n).observe (frame (request r) xs m) = true := by
  dsimp only [requestGoal]
  apply decide_eq_true
  repeat' first | apply And.intro | kernel_rfl

theorem writerRun (data : Tables img) (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run writerPC (frame (writerRegs (padInput r)) st rest) writer Allocation.imageBank =
      some (requestPC,frame (request r) st rest) := by
  have setup : Early.run writerPC (frame (writerRegs (padInput r)) st rest) writer Allocation.imageBank =
      Early.run (writerPC+0x10) (frame ((((((writerRegs (padInput r)).set 13 infoText).set 10 0x44424000).set 12
        (infoText+4)).set 17 0x4442434e).set 16 2) st rest) (writer.drop 6) Allocation.imageBank :=
    by kernel_rfl
  rw [setup]
  dsimp only [writer,List.drop]
  rw [load .lbu 10 13 0 infoText requestPC (data.first.word ro)]
  rfl

theorem requestStep (sub : Allocation.imageBank.Within b.ram) (data : Tables img)
    (h : Report b (frame r st rest)) (ro : ReadOnly img (Node.Cpus.memory (spill r st) rest)) :
    toWriter.step b.ram tagPC (frame (regs r) (spill r st) rest) =
      some (requestPC,frame (request r) (buffer r st) rest) := by
  obtain ⟨_,_,_,_,_,_,_,_,arg,_⟩ := h.arguments
  rw [route_step]
  apply run_of_within sub
  have out := display data ro h.stack arg
  have constants : ReadOnly img (Node.Cpus.memory (buffer r st) rest) := ReadOnly.newStack ro _
  have joined := chain out (chain (padRun (padInput r) (spill r st) rest (by kernel_rfl) (by kernel_rfl))
    (chain (emitRun data constants (by kernel_rfl) (by kernel_rfl)) (writerRun data constants)))
  simpa only [sites,List.append_assoc,buffer] using joined

def AtRequest (img : Image) (b : BootConfig) (s : State) (n : Nat) : Prop :=
  ∃ r xs m, program.run b.ram KA.nodeFind s n = some (KA.fmtWrite,frame r xs m) ∧
    Report b (frame r xs m) ∧ ReadOnly img (Node.Cpus.memory (buffer r xs) m) ∧
    toWriter.run b.ram KA.nodeFind s (n+2) =
      some (requestPC,frame (request r) (buffer r xs) m)

theorem Reached.next {s : State} {n : Nat} (previous : Reached img b s n)
    (sub : Allocation.imageBank.Within b.ram) (data : Tables img) :
    AtRequest img b s n := by
  obtain ⟨r,xs,m,old,report,ro,hit⟩ := previous
  have one : toWriter.run b.ram tagPC (frame (regs r) (spill r xs) m) 1 =
      some (requestPC,frame (request r) (buffer r xs) m) := by
    rw [Replay.Program.run,requestStep sub data report ro]
    rfl
  exact ⟨r,xs,m,old,report,ReadOnly.newStack ro _,
    Replay.Program.chain (m := n+1) (n := 1) (Replay.Program.run_insert blank hit) one⟩

end M0.Runtime.Format
