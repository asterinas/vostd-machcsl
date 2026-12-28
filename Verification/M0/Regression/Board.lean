import M0.Boot.Firmware.ResetPath

/-! Shared regression boards and the two variable instructions of the reset stub. -/
namespace M0.Regression
open MachCSL

def machineAt (n mib : Nat) : MachineConfig := ⟨n,⟨0x80000000,mib * 2^20⟩⟩

macro "regression_stub " hart:num upper:num : term =>
  `(show Reset.Args from
    ⟨$hart,$upper,
      Bare.base (($hart : BitVec 12) ++ 0x00513#20) (.addi 10 0 $hart),
      Bare.base (($upper : BitVec 20) ++ 0x597#12) (.auipc 11 $upper),
      rfl,rfl,rfl,rfl⟩)

macro "compatible_board" : tactic =>
  `(tactic| exact ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,
      by decide,by decide,by decide⟩)

macro "regression_window" : command =>
  `(local instance : Reset.StubWindow where
      below := by decide
      covered := ⟨by decide,by decide⟩
      base := rfl)

macro "regression_board " hw:term : command =>
  `(
    local instance : Board := ⟨$hw,by compatible_board⟩
    regression_window
  )

example : (regression_stub 0 0x7e00) = Reset.reference := rfl

end M0.Regression
