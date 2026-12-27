import M0.Memory.Regions.Reserved.Data
import MachCSL.URunRW

/-! Reuse the earlier FDT blocks. The schedules may repeat a block, but
the ELF and the persistent instruction bytes are checked once per site. -/
namespace M0.Regions.Reserved
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3500000
set_option maxRecDepth 65536

def table := (Args.table ++ Search.Extra.all) ++ Sites.all
def extraRows := code Sites.all.flatten

def projectRO (ro : Bytes) : Bytes := roNames.overlay (roTable.overlay ro)
def projectDT (dt : Bytes) : Bytes := dtStrings.overlay (dtStruct.overlay dt)

def inputOK (ro dt : Bytes) : Bool :=
  roTable.matchesBytes ro && roNames.matchesBytes ro &&
  dtStruct.matchesBytes dt && dtStrings.matchesBytes dt

theorem project_eq (ro dt : Bytes) (h : inputOK ro dt = true) :
    projectRO ro = ro ∧ projectDT dt = dt := by
  simp only [inputOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ht, hn⟩, ha⟩, hb⟩ := h
  simp only [projectRO, projectDT, Sample.overlay_eq _ _ ht, Sample.overlay_eq _ _ hn,
    Sample.overlay_eq _ _ ha, Sample.overlay_eq _ _ hb, and_self]

def Certificate (a b : Point) (route : List Nat) : Prop :=
  ∀ (r : RegMap) (lo gap ro dt : Bytes),
    observe a.pc (a.seed r lo gap (projectRO ro) (projectDT dt))
      (replay table route) b.pc b.inspect = some (sharedMem (projectRO ro) (projectDT dt))

end M0.Regions.Reserved
