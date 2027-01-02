import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Normal
import M0.DeviceTree.Parser.Bytes

/-! The FDT grammar requires an empty name for the unique root.
Check its one byte at the linked read instruction. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {start j k limit stop len : Nat}

open Padding (Pads)


open ByteScan (Storage)

omit [Stack.Window] in
private theorem nul {n : Nat} (ok : Fdt.cstr dt j n = some []) :
    Dtb.byte dt j = 0 := by
  cases n with
  | zero => cases ok
  | succ n =>
    rw [Fdt.cstr] at ok
    dsimp only at ok
    split at ok
    · rename_i h
      exact BitVec.eq_of_toNat_eq ((Reloc.byteNat _ _).trans (beq_iff_eq.mp h))
    obtain ⟨_,_,absurd⟩ := Option.map_eq_some_iff.mp ok
    cases absurd

def readName := rv_pc% KA.nodeFind [77]
def saveName := rv_pc% KA.nodeFind [97]
private def readCode := rv_sites% KA.snapshot [readName,rv_pc% KA.nodeFind [79]]

theorem empty (src : Source d dt) (name : SkipReturn.Label dt mask j limit [])
    (room : j+4 < dt.size) (ptr : s.regs.get 14 = .ptr (addr j+4)) :
    Family.step mask d readName s = some (saveName,⟨s.regs.set 15 (.lit 0),s.cells⟩) := by
  have actual := Storage.read (h:=mask) (d:=d) .tree .unsigned s (j+4)
    (decide_eq_true name.span) (by change _ < d.size;rwa [src.size])
    (by rw [src.size]; exact src.small)
  change decide (mask.outside (addr (j+4)+0).toNat 1) = true ∧
    fetch d s.cells .lbu (.ptr (addr (j+4)+0)) = some (.lit ((d.text (j+4)).setWidth 64)) at actual
  rw [src.text,nul name.cstr] at actual
  have byte : Nop.byte mask d s.cells .lbu (addr (j+4)+0) (.lit 0) :=
    ⟨of_decide_eq_true actual.1,actual.2⟩
  rw [SkipTail.add4] at ptr
  cases s with
  | mk r cs =>
    change Family.sites mask d readName ⟨r,cs⟩ readCode = _
    unfold readCode
    rw [SkipEnter.byte .lbu 15 14 0 (.lit 0) byte ptr]
    rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
