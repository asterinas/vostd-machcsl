import M0.Runtime.Init.KernelInit.Cpus
import M0.Runtime.Init.KernelInit.IsaData

/-! Parse the ISA strings on the measured QEMU device tree, stopping at
the first LR of the ISA Once initializer. Both globals read before that
instruction are backed by the original cleared BSS in the reset proof. -/
namespace M0.KernelInit.Isa
open MachCSL LeanRV64D M0.Bare M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 14000000

def table := Cpus.table ++ Sites.all
def program := replay table indices
def extraRows := code Sites.all.flatten
def acquirePC := KA.isaSlow + 0xe
def flag := KA.isaExtensions + 16
def flagPA := KA.highPA flag
def logPA := KA.highPA KA.logLevel

def projectRO (ro : Bytes) := roNames.overlay (roTable.overlay ro)
def projectDT (dt : Bytes) := dtStrings.overlay (dtStruct.overlay dt)

def inputOK (ro dt : Bytes) : Bool :=
  roTable.matchesBytes ro && roNames.matchesBytes ro &&
    dtStruct.matchesBytes dt && dtStrings.matchesBytes dt

theorem project_eq (ro dt : Bytes) (h : inputOK ro dt = true) :
    projectRO ro = ro ∧ projectDT dt = dt := by
  simp only [inputOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ht, hn⟩, ha⟩, hb⟩ := h
  simp only [projectRO, projectDT, Sample.overlay_eq _ _ ht, Sample.overlay_eq _ _ hn,
    Sample.overlay_eq _ _ ha, Sample.overlay_eq _ _ hb, and_self]

def shared (ro dt : Bytes) : Memory :=
  ⟨logPA, 1, fun _ => 0⟩ :: ⟨flagPA, 4, fun _ => 0⟩ :: sharedMem ro dt

def prepare (xs : Bytes) :=
  write (Cpus.project (Cpus.linkedSP xs) 0x2e80 Cpus.values) 0x2f00 1 0

def start (r : RegMap) (xs ro dt : Bytes) : State :=
  ⟨r.set 2 frameSP, work (prepare xs) (shared (projectRO ro) (projectDT dt))⟩

theorem start_eq (r : RegMap) (xs ro dt : Bytes) (hc : Cpus.check r xs = true)
    (hi : inputOK ro dt = true) :
    start r xs ro dt = ⟨r, work xs (shared ro dt)⟩ := by
  simp only [Cpus.check, Bool.and_eq_true, checkWord_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨hsp,hpc⟩,ht⟩,hz⟩ := hc
  rw [start, set_known r _ _ hsp, prepare, Cpus.linkedSP, Dram.unchanged _ hpc,
    Cpus.project_eq_of_present _ _ _ ht, Collect.sameByte _ hz,
    (project_eq _ _ hi).1, (project_eq _ _ hi).2]

def low : Addr := 0x27e5c80011ad
def high : Addr := 0x20250090
def resumePC := KA.extensionInit + 0x7c4
def sp := frameSP - 16

def check (r : RegMap) (xs : Bytes) :=
  checkWord (r.get 2) sp && checkWord (r.get 10) KA.isaExtensions &&
  checkWord (r.get 11) low && checkWord (r.get 12) high && checkWord (r.get 13) flag &&
  checkWord (r.get 14) 255 && checkWord (r.get 15) 1 &&
  checkWord (read xs 0x2de8 8) resumePC && checkWord (read xs 0x30c8 8) Cpus.savedPC

theorem count : program.length = 25643 := by decide +kernel

theorem certificate (r : RegMap) (xs ro dt : Bytes) :
    observe Cpus.donePC (start r xs ro dt) program acquirePC (observeFrame check) =
      some (shared (projectRO ro) (projectDT dt)) := by
  kernel_rfl

end M0.KernelInit.Isa
