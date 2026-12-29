import M0.Runtime.Atomic

/-! Exercise the boot oracle inside larger spans. Changing an address,
a register operand, the saved word or the owned range must not certify
an atomic transition. -/

namespace Tests.M0.Atomic
open MachCSL LeanRV64D _root_.M0 M0.Bare M0.Mapped M0.Early M0.Runtime M0.Runtime.Atomic

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def allRows := pieces.flatMap Replay.Piece.rows

theorem count : allRows.length = 41 ∧ (allRows.map Prod.fst).Nodup := by decide +kernel

private def zero : RegMap := fun _ => 0
private def test (p : Replay.Piece) (r : RegMap) (a : PAddr) (n : Nat)
    (v v' : BitVec (8*n)) (goal : PAddr) (d : Reg) : Bool :=
  let s : State := ⟨r, [⟨0x80100000, 4096, fun _ => 0⟩,
    ⟨a - 8,24,write (fun _ => 3) 8 n v⟩]⟩
  match p.run kernelWindow s with
  | some (pf,⟨t,[_,m]⟩) =>
    pf == goal && t.get d == 0 && read m.bytes 8 n == v' && m.bytes 7 == 3 && m.bytes (8+n) == 3
  | _ => false

theorem isaOK : test isa (((zero.set 13 KernelInit.Isa.flag).set 14 255).set 15 1)
    KernelInit.Isa.flagPA 4 0 1 KernelInit.Isa.testPC 17 = true := by decide +kernel

theorem loggerOK : test logger ((zero.set 12 KA.logState).set 14 1)
    Logger.statePA 8 0 1 Logger.storesPC 13 = true := by decide +kernel

theorem commandOK : test commandOnce (((zero.set 10 KA.cmdOnce).set 13 255).set 14 1)
    Logger.Command.pa 4 0 1 (rv_pc% KA.cmdSlow [19]) 16 = true := by decide +kernel

theorem apOK : test apOnce (((zero.set 13 apFlag).set 14 255).set 15 1)
    (KA.highPA apFlag) 4 0 1 (Blocks.apOnceStart+0x2e) 17 = true := by decide +kernel

theorem allocatorOK : test allocator ((zero.set 8 KA.allocator).set 10 1)
    (KA.highPA KA.allocator) 4 0 1 (rv_pc% KA.allocatorInit [10]) 11 = true := by decide +kernel

theorem earlyOK : test earlyAlloc ((zero.set 12 KA.allocator).set 13 1)
    (KA.highPA KA.allocator) 4 0 1 (rv_pc% KA.earlyAlloc [6]) 14 = true := by decide +kernel

theorem serialOK : test serial (((zero.set 11 KA.serialPort).set 10 8).set 12 1)
    Rust.serialPA 4 2 0x102 FrameMeta.formatPC 13 = true := by decide +kernel

theorem cpuOK : (cpuStatus.run kernelWindow ⟨zero, []⟩).map Prod.fst =
    some (rv_pc% KA.ostdInit [43]) := by decide +kernel

theorem logOK : (logStatus.run kernelWindow ⟨zero, []⟩).map Prod.fst =
    some (rv_pc% KA.writeLog [52]) := by decide +kernel

private def args : RegMap := (zero.set 8 KA.allocator).set 10 1
private def slot (n : Nat) (b : BitVec 8) : Memory := [⟨KA.highPA KA.allocator, n, fun _ => b⟩]

theorem reject :
    (allocator.run kernelWindow ⟨args.set 8 KA.logState, slot 4 0⟩).isNone = true ∧
    (allocator.run kernelWindow ⟨args.set 10 0, slot 4 0⟩).isNone = true ∧
    (allocator.run kernelWindow ⟨args, []⟩).isNone = true ∧
    (allocator.run kernelWindow ⟨args, slot 3 0⟩).isNone = true ∧
    (allocator.run kernelWindow ⟨args, slot 4 1⟩).isNone = true := by decide +kernel

/-- A failed guard has no certified successful exit. In particular a
busy Once word and a nonzero serial lock cannot use the free case. -/
theorem busy :
    let r := ((zero.set 13 KernelInit.Isa.flag).set 14 255).set 15 1
    let m : Memory := [⟨KernelInit.Isa.flagPA,4,fun _ => 0⟩]
    let busy : Memory := [⟨KernelInit.Isa.flagPA,4,nthByte (n := 4) 1⟩]
    let port : Memory := [⟨Rust.serialPA,4,nthByte (n := 4) 0x102⟩]
    (isa.run kernelWindow ⟨r.set 14 0,m⟩).isNone = true ∧
    (isa.run kernelWindow ⟨r.set 15 0,m⟩).isNone = true ∧
    (isa.run kernelWindow ⟨r,busy⟩).isNone = true ∧
    (serial.run kernelWindow
      ⟨((zero.set 11 KA.serialPort).set 10 8).set 12 1,port⟩).isNone = true := by decide +kernel

end Tests.M0.Atomic
