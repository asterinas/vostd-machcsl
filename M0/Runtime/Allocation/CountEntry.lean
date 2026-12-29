import M0.Runtime.Allocation.CountFrame
import M0.Layout.DecodedAddress

/-! Enter the FDT CPU iterator with the published global device tree.
No CPU count or selected branch is assumed at this call site. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report M0.Rust.PostFdt

set_option maxHeartbeats 2800000
set_option maxRecDepth 32768

def callRegs (r : RegMap) := (r.set 1 (PcRel.upper Logger.retPC KA.processorCount)).set 1 link
def pushed (r : RegMap) := (callRegs r).set 2 sp

/-- count_processors computes its own shared base for DEVICE_TREE.
Check the signed byte load against the published Once slot, independently
of where the linker places the logger. -/
private def treeBase := rv_addr% KA.initSnapshot
  [(rv_pc% KA.processorCount [14]), (rv_pc% KA.processorCount [15])]
private def flagDisp := PcRel.lo12 treeBase Regions.fdtStatus

def flagRegs (r : RegMap) :=
  ((pushed r).set 10 (PcRel.upper (rv_pc% KA.processorCount [14]) treeBase)).set 10 treeBase
def checked (r : RegMap) := ((flagRegs r).set 11 2).set 12 2
def cpusArgs (r : RegMap) :=
  let a := ((checked r).set 8 (sp+0x40)).set 11 KA.deviceTree
  let t := (a.set 10 (sp+8)).set 1 (PcRel.upper (rv_pc% KA.processorCount [23]) KA.cpus)
  t.set 1 (rv_pc% KA.processorCount [25])

variable {b : BootConfig} {r : RegMap} {m : Memory}

private theorem save {allowHigh : Bool} (p : Plan b allowHigh) (mem : Space b m) (hs : r.get 2 = KernelInit.linked.second) :
    ∃ t, program.step b.ram KA.processorCount ⟨callRegs r,m⟩ =
      suffixRun processorCount_at0 14 b.ram ((rv_pc% KA.processorCount [14]),⟨pushed r,t⟩) ∧
      Writes m t base 104 ∧ Restores (pushed r) t := by
  have eq : program.step b.ram KA.processorCount ⟨callRegs (r.set 2 KernelInit.linked.second),m⟩ =
      stores b.ram (suffixRun processorCount_at0 14 b.ram) (rv_pc% KA.processorCount [1]) saved
        ((rv_pc% KA.processorCount [1]), ⟨pushed (r.set 2 KernelInit.linked.second),m⟩) := by kernel_rfl
  rw [set_known _ _ _ hs] at eq
  obtain ⟨t, run, w, held, _⟩ := push p (r := pushed r) rfl (suffixRun processorCount_at0 14 b.ram)
    (rv_pc% KA.processorCount [1]) saved (slots mem) validSaved (by decide +kernel)
  exact ⟨t,eq.trans run,w,held⟩

private theorem published {allowHigh : Bool} (p : Plan b allowHigh) (r : RegMap) (h : Word m oncePA 1 2) :
    suffixRun processorCount_at0 14 b.ram ((rv_pc% KA.processorCount [14]),⟨pushed r,m⟩) =
      some ((rv_pc% KA.processorCount [20]),⟨checked r,m⟩) := by
  have eq : suffixRun processorCount_at0 14 b.ram ((rv_pc% KA.processorCount [14]),⟨pushed r,m⟩) =
      (Act.run (rv_pc% KA.processorCount [16]) (rv_pc% KA.processorCount [17]) ⟨flagRegs r,m⟩
        (.load .lb 11 10 flagDisp) b.ram).bind (suffixRun processorCount_at0 17 b.ram) := by kernel_rfl
  rw [eq,load (op := .lb) (r := flagRegs r) (d := 11) (rs := 10) (k := flagDisp)
    (va := Regions.fdtStatus) (a := oncePA) (by rfl) (by rfl)
    (p.legal Regions.fdtStatus 1) h (by decide), Option.bind_some]
  rfl

theorem start {allowHigh : Bool} (p : Plan b allowHigh) (mem : Space b m) (hs : r.get 2 = KernelInit.linked.second)
    (tree : Word m oncePA 4 2) :
    ∃ t, program.run b.ram Logger.retPC ⟨r,m⟩ 3 = some (KA.cpus,⟨cpusArgs r,t⟩) ∧
      Writes m t base 104 ∧ Restores (pushed r) t ∧ Space b t := by
  have call : program.step b.ram Logger.retPC ⟨r,m⟩ =
      some (KA.processorCount,⟨callRegs r,m⟩) := by kernel_rfl
  obtain ⟨t, save, w, held⟩ := save p mem hs
  have check := published p r (w.keep (Log.byte mem.sep tree) (by decide +kernel))
  have enter : program.step b.ram (rv_pc% KA.processorCount [20]) ⟨checked r,t⟩ =
      some (KA.cpus,⟨cpusArgs r,t⟩) := by kernel_rfl
  have trace := first call (first (save.trans check) (first (k := 0) enter rfl))
  exact ⟨t,trace,w,held,mem.transport (runShape trace)⟩

end M0.Runtime.Allocation.Processors
