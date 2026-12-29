import M0.Runtime.Allocation.Observe

/-! Store the table pointer and number of APs, execute the release
fence and byte store, and return to the CPU initialization code. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

def readyRegs (r : RegMap) := (busyRegs r).set 11 2
def doneRegs (r : RegMap) := ((readyRegs r).set 1 resume).set 2 KernelInit.linked.second

variable {b : BootConfig} {m : Memory} {r old : RegMap}

theorem OnceArgs.ptr (args : OnceArgs b r) :
    (busyRegs r).get 10 = cpuLocalStorages := args.dst

private theorem writeBase {allowHigh : Bool} (p : Plan b allowHigh) (args : OnceArgs b r) (h : Empty m) :
    program.step b.ram (rv_pc% KA.apOnce [31]) ⟨busyRegs r,claim m⟩ =
      suffixRun apOnce_at31 1 b.ram ((rv_pc% KA.apOnce [32]),
        ⟨busyRegs r,put storages 8 (direct (table b)) (claim m)⟩) := by
  have eq : program.step b.ram (rv_pc% KA.apOnce [31]) ⟨busyRegs r,claim m⟩ =
      (Act.run (rv_pc% KA.apOnce [31]) (rv_pc% KA.apOnce [32]) ⟨busyRegs r,claim m⟩
        (.store .sd 10 11 0) b.ram).bind (suffixRun apOnce_at31 1 b.ram) := by kernel_rfl
  have cell : Has (claim m) storages 8 := ((show Has m storages 8 from ⟨_,h.base⟩).put _ _ _).put _ _ _
  rw [eq,store (op := .sd) (r := busyRegs r) (rs := 10) (rt := 11) (k := 0)
    (va := cpuLocalStorages) (a := storages) (by rw [args.ptr]; rfl) (by rfl)
    (p.legal cpuLocalStorages 8) cell, Option.bind_some]
  change suffixRun apOnce_at31 1 b.ram ((rv_pc% KA.apOnce [32]),
    ⟨busyRegs r,put storages 8 (r.get 11) (claim m)⟩) = _
  rw [args.base]

private theorem writeLength {allowHigh : Bool} (p : Plan b allowHigh) (args : OnceArgs b r) (h : Empty m) :
    suffixRun apOnce_at31 1 b.ram ((rv_pc% KA.apOnce [32]),
        ⟨busyRegs r,put storages 8 (direct (table b)) (claim m)⟩) =
      suffixRun apOnce_at31 2 b.ram ((rv_pc% KA.apOnce [33]),⟨busyRegs r,data b m⟩) := by
  let t := put storages 8 (direct (table b)) (claim m)
  have eq : suffixRun apOnce_at31 1 b.ram ((rv_pc% KA.apOnce [32]), ⟨busyRegs r,t⟩) =
      (Act.run (rv_pc% KA.apOnce [32]) (rv_pc% KA.apOnce [33]) ⟨busyRegs r,t⟩
        (.store .sd 10 12 8) b.ram).bind (suffixRun apOnce_at31 2 b.ram) := by kernel_rfl
  have cell : Has t (storages+8) 8 :=
    (((show Has m (storages+8) 8 from ⟨_,h.count⟩).put _ _ _).put _ _ _).put _ _ _
  refine eq.trans ?_
  rw [store (op := .sd) (r := busyRegs r) (rs := 10) (rt := 12) (k := 8)
    (va := cpuLocalStorages+8) (a := storages+8) (by rw [args.ptr]; rfl) (by rfl)
    (p.legal (cpuLocalStorages+8) 8) cell, Option.bind_some]
  change suffixRun apOnce_at31 2 b.ram ((rv_pc% KA.apOnce [33]),
    ⟨busyRegs r,put (storages+8) 8 (r.get 12) t⟩) = _
  rw [args.count]
  rfl

private theorem writeDone {allowHigh : Bool} (p : Plan b allowHigh) (args : OnceArgs b r) (h : Empty m) :
    suffixRun apOnce_at31 2 b.ram ((rv_pc% KA.apOnce [33]),⟨busyRegs r,data b m⟩) =
      suffixRun apOnce_at31 5 b.ram ((rv_pc% KA.apOnce [36]),⟨readyRegs r,publish b m⟩) := by
  have eq : suffixRun apOnce_at31 2 b.ram ((rv_pc% KA.apOnce [33]),⟨busyRegs r,data b m⟩) =
      (Act.run (rv_pc% KA.apOnce [35]) (rv_pc% KA.apOnce [36]) ⟨readyRegs r,data b m⟩
        (.store .sb 10 11 16) b.ram).bind (suffixRun apOnce_at31 5 b.ram) := by kernel_rfl
  have cell : Has (data b m) flag 1 := (release (h.busy b).2 (h.busy b).1).1
  have dst : (readyRegs r).get 10 = cpuLocalStorages := args.dst
  rw [eq,store (op := .sb) (r := readyRegs r) (rs := 10) (rt := 11) (k := 16)
    (va := Atomic.apFlag) (a := flag) (by rw [dst]; rfl) (by rfl)
    (p.legal Atomic.apFlag 1) cell, Option.bind_some]
  rfl

theorem finishOnce {allowHigh : Bool} (p : Plan b allowHigh) (args : OnceArgs b r) (h : Empty m) (ok : Has m onceRA 8) :
    program.step b.ram (rv_pc% KA.apOnce [31]) ⟨busyRegs r,claim m⟩ =
      some (resume,⟨doneRegs r,publish b m⟩) := by
  have eq : suffixRun apOnce_at31 5 b.ram ((rv_pc% KA.apOnce [36]),⟨readyRegs r,publish b m⟩) =
      (Act.run (rv_pc% KA.apOnce [36]) (rv_pc% KA.apOnce [37]) ⟨readyRegs r,publish b m⟩
        (.load .ld 1 2 8) b.ram).bind (suffixRun apOnce_at31 6 b.ram) := by kernel_rfl
  rw [writeBase p args h,writeLength p args h,writeDone p args h,eq,
    load (op := .ld) (r := readyRegs r) (rs := 2) (d := 1) (k := 8)
      (va := KernelInit.linked.second - 8) (a := onceRA)
      (by change KernelInit.linked.second - 16 + BitVec.signExtend 64 (8#12) = _; decide +kernel)
      (by rfl) (p.legal (KernelInit.linked.second - 8) 8) (savedLink ok b) (by decide),
    Option.bind_some]
  rfl

theorem runOnce {allowHigh : Bool} (p : Plan b allowHigh) (args : OnceArgs b r) (h : Empty m) (ok : Has m onceRA 8) :
    program.run b.ram apOnceStart ⟨r,m⟩ 4 = some (resume,⟨doneRegs r,publish b m⟩) :=
  first (startOnce p args ok) (transfer (onceLock h _ _) (first (k := 0) (finishOnce p args h ok) rfl))

theorem publishCopies {allowHigh : Bool} (p : Plan b allowHigh) (h : Empty m) (regs : LoopRegs b (b.harts-1) r)
    (slots : Stack.Restores old m) (link : old.get 1 = resume) :
    program.run b.ram exitPC ⟨r,m⟩ 7 =
      some (resume,⟨doneRegs (calledOnce b old r),publish b m⟩) := by
  have cell : Has m onceRA 8 := ⟨_,slots (1,72) (by simp [stackRegs])⟩
  exact transfer (onceCall p h regs slots) (runOnce p (callArgs b link _) h cell)

end M0.Runtime.Allocation
