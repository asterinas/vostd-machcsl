import M0.Runtime.Init.KernelInit.Isa
import M0.Runtime.Init.KernelInit.ProcessorsData

/-! count_processors traverses the FDT and uses a short aligned memcpy.
Only SP and the selected FDT and read-only bytes are prerequisites. -/
namespace M0.KernelInit.Processors
open MachCSL LeanRV64D M0.Bare M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def table := Isa.table ++ Sites.all
def program := replay table indices
def startPC := KA.ostdInit + 0x7a
def retPC := KA.ostdInit + 0x82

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

def start (r : RegMap) (xs ro dt : Bytes) : State :=
  ⟨r.set 2 linked.second, work xs (sharedMem (projectRO ro) (projectDT dt))⟩

def check (r : RegMap) (_ : Bytes) :=
  checkWord (r.get 2) linked.second && checkWord (r.get 10) 1 &&
    checkWord (r.get 11) (BitVec.ofNat 64 bootConfig.harts)

def sp := linked.second - 0x230
def src := sp + 0x40
def dst := sp + 0x90
def resumePC := KA.processorCount + 0x60
def before := replay table (indices.take 2530)
def after := replay table (indices.drop 2549)

def ready (r : RegMap) (xs : Bytes) :=
  checkWord (r.get 1) resumePC && checkWord (r.get 2) sp && checkWord (r.get 8) src &&
  checkWord (r.get 10) dst && checkWord (r.get 11) src && checkWord (r.get 12) 80 &&
  checkWord (read xs 0x30c8 8) retPC && Cpus.present xs 0x2ea8 Cpus.values && xs 0x2f28 == 0

def copied (xs : Bytes) : Bytes :=
  cat 0x2ee0 xs (cat 0x50 (slice xs 0x2ee0) (cat 0x50 (slice xs 0x2ee0) (slice xs 0x2f80)))

def prepare (xs : Bytes) :=
  write (Cpus.project (write xs 0x30c8 8 retPC) 0x2ea8 Cpus.values) 0x2f28 1 0

theorem count : program.length = 25559 ∧ before.length = 11895 ∧ after.length = 13590 ∧
    before.length + Copy.rows.length + 9 * (Copy.loopAt KA.linked).length + after.length =
      program.length := by decide +kernel

theorem first (r : RegMap) (xs ro dt : Bytes) :
    observe startPC (start r xs ro dt) before Copy.entry (observeFrame ready) =
      some (sharedMem (projectRO ro) (projectDT dt)) := by
  kernel_rfl

theorem last (r : RegMap) (xs ro dt : Bytes) :
    observe resumePC ⟨(r.set 2 sp).set 8 src,
        work (copied (prepare xs)) (sharedMem (projectRO ro) (projectDT dt))⟩
      after retPC (observeFrame check) = some (sharedMem (projectRO ro) (projectDT dt)) := by
  kernel_rfl

end M0.KernelInit.Processors
