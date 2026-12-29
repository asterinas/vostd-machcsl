import M0.Runtime.Format.Pad
import M0.Runtime.WriteStr.Link

/-! Enter the SBI debug console implementation selected by the OSTD
writer. The first request is for the ASCII byte I. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

def request (r : RegMap) (d : LogFrame := .metadata) :=
  WriteStr.requestAt (writerRegs (padInput r d) d) infoText 4 0x49

def buffer (r : RegMap) (st : Bytes) (d : LogFrame := .metadata) :=
  pushed (padInput r d) (spill r st d) d

def requestGoal (n : Nat) : Goal :=
  ⟨n+2,requestPC,fun t => decide (t.regs.get 10 = 0x49 ∧ t.regs.get 16 = 2 ∧
    t.regs.get 17 = 0x4442434e ∧ t.regs.get 13 = infoText ∧ t.regs.get 12 = infoText+4 ∧
    t.regs.get 2 = localSP ∧ t.regs.get 1 = (rv_pc% KA.fmtWrite [35]))⟩

variable {img : Image} {r : RegMap} {st : Bytes} {rest : Memory} {b : BootConfig}

theorem request_observed (n : Nat) (r : RegMap) (xs : Bytes) (m : Memory) :
    (requestGoal n).observe (frame (request r) xs m) = true := by
  dsimp only [requestGoal]
  apply decide_eq_true
  repeat' first | apply And.intro | kernel_rfl

theorem writerRun (d : LogFrame) (data : Tables img) (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run writerPC (frame (writerRegs (padInput r d) d) st rest) writer Allocation.imageBank =
      some (requestPC,frame (request r d) st rest) := by
  exact WriteStr.startAt (p := infoText) (n := 4) (r := writerRegs (padInput r d) d) (bank := Allocation.imageBank)
    (m := Node.Cpus.memory st rest) (x := 0x49)
    (by kernel_rfl) (by kernel_rfl) (by decide) (by decide +kernel) (data.first.word ro)

theorem toRequest (d : LogFrame) (data : Tables img) (h : LevelArgs d (Node.Cpus.memory st rest))
    (arg : r.get 12 = formatString)
    (ro : ReadOnly img (Node.Cpus.memory (spill r st d) rest)) :
    Early.run tagPC (frame (regs r d) (spill r st d) rest) sites Allocation.imageBank =
      some (requestPC,frame (request r d) (buffer r st d) rest) := by
  have out := display d data ro h arg
  have constants : ReadOnly img (Node.Cpus.memory (buffer r st d) rest) := ReadOnly.newStack ro _
  have joined := chain out (chain (padRun d (padInput r d) (spill r st d) rest (by kernel_rfl) (by kernel_rfl))
    (chain (emitRun d data constants (by kernel_rfl) (by kernel_rfl)) (writerRun d data constants)))
  simpa only [sites,List.append_assoc,buffer] using joined

theorem requestStep (sub : Allocation.imageBank.Within b.ram) (data : Tables img)
    (h : Report b (frame r st rest)) (ro : ReadOnly img (Node.Cpus.memory (spill r st) rest)) :
    toWriter.step b.ram tagPC (frame (regs r) (spill r st) rest) =
      some (requestPC,frame (request r) (buffer r st) rest) := by
  obtain ⟨_,_,_,_,_,_,_,_,arg,_⟩ := h.arguments
  rw [route_step]
  apply run_of_within sub
  obtain ⟨_,_,_,_,_,level,_,_,_,first,target,_⟩ := h.stack
  exact toRequest .metadata data ⟨level,first,target⟩ arg ro

def AtRequest (img : Image) (b : BootConfig) (s : State) (n : Nat) : Prop :=
  ∃ r xs m, Origin img b s n r xs m ∧ ReadOnly img (Node.Cpus.memory (buffer r xs) m) ∧
    toWriter.run b.ram KA.nodeFind s (n+2) =
      some (requestPC,frame (request r) (buffer r xs) m)

theorem Reached.next {s : State} {n : Nat} (previous : Reached img b s n)
    (sub : Allocation.imageBank.Within b.ram) (data : Tables img) :
    AtRequest img b s n := by
  obtain ⟨r,xs,m,old,ro,hit⟩ := previous
  have one : toWriter.run b.ram tagPC (frame (regs r) (spill r xs) m) 1 =
      some (requestPC,frame (request r) (buffer r xs) m) := by
    rw [Replay.Program.run,requestStep sub data old.post.report ro]
    rfl
  exact ⟨r,xs,m,old,ReadOnly.newStack ro _,
    Replay.Program.chain (m := n+1) (n := 1) (Replay.Program.run_insert blank hit) one⟩

end M0.Runtime.Format
