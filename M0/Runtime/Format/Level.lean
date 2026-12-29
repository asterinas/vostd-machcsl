import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.Format.Argument

/-! The OSTD display implementation indexes two ELF tables with the
level byte in the caller's record. Index six selects the four-byte
string INFO. The tail jump passes the formatter and slice to pad. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

def padInput (r : RegMap) (d : LogFrame := .metadata) :=
  let s := (((argument r d).set 10 6).set 12 (PcRel.upper (rv_next% levelPC [1]) levelSizes)).set 12 levelSizes
  let s := ((s.set 13 (PcRel.upper (rv_next% levelPC [3]) levelNames)).set 14 48).set 13 levelNames
  let s := ((s.set 10 (levelSizes+6)).set 13 (levelNames+48)).set 12 4
  (((s.set 13 infoText).set 10 (localSP d)).set 11 infoText).set 6 (PcRel.upper (rv_next% levelPC [12]) padPC)

variable {r : RegMap} {st : Bytes} {rest : Memory} {img : Image} {b : BootConfig}

theorem levelRun (d : LogFrame) (data : Tables img) (ro : ReadOnly img (Node.Cpus.memory st rest))
    (byte : Report.Word (Node.Cpus.memory st rest) (physical (d.caller+15)) 1 6) :
    Early.run levelPC (frame (argument r d) st rest) level Allocation.imageBank =
      some (padPC,frame (padInput r d) st rest) := by
  unfold level
  rw [load .lbu 10 10 0 (d.caller+15) (rv_next% levelPC [1]) byte,
      Node.core (rv_next% levelPC [2]) 12 (PcRel.upper (rv_next% levelPC [1]) levelSizes),
      Node.core (rv_next% levelPC [3]) 12 levelSizes,
      Node.core (rv_next% levelPC [4]) 13 (PcRel.upper (rv_next% levelPC [3]) levelNames),
      Node.core (rv_next% levelPC [5]) 14 48,
      Node.core (rv_next% levelPC [6]) 13 levelNames,
      Node.core (rv_next% levelPC [7]) 10 (levelSizes+6),
      Node.core (rv_next% levelPC [8]) 13 (levelNames+48),
      load .lbu 12 10 0 (levelSizes+6) (rv_next% levelPC [9]) (data.size.word ro),
      load .ld 13 13 0 (levelNames+48) (rv_next% levelPC [10]) (data.name.word ro)]
  cases d <;> kernel_rfl

theorem display (d : LogFrame) (data : Tables img) (ro : ReadOnly img (Node.Cpus.memory (spill r st d) rest))
    (report : LevelArgs d (Node.Cpus.memory st rest)) (arg : r.get 12 = formatString) :
    Early.run tagPC (frame (regs r d) (spill r st d) rest) (tags ++ (choose ++ (invoke ++ level)))
        Allocation.imageBank =
      some (padPC,frame (padInput r d) (formatter (spill r st d) d) rest) := by
  have byte := report.level
  have eq : ∀ j, d.top ≤ j → formatter (spill r st d) d j = st j := by
    intro j hi
    have bound : 0x70 ≤ d.top := by cases d <;> decide +kernel
    simp only [formatter,write,ite_eq_right (show ¬((d.top - 0x60) ≤ j ∧ j < (d.top - 0x60)+8) by omega),
      ite_eq_right (show ¬((d.top - 0x68) ≤ j ∧ j < (d.top - 0x68)+8) by omega),
      ite_eq_right (show ¬((d.top - 0x70) ≤ j ∧ j < (d.top - 0x70)+8) by omega),untouchedAt d r st j (.inr hi)]
  exact chain (tagRun d data ro arg) (chain (chooseRun d arg)
    (chain (invokeFromStack d r report) (levelRun d data (ReadOnly.newStack ro _) (keepStackAt d byte eq))))

end M0.Runtime.Format
