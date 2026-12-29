import M0.Code.Advance
import M0.Runtime.PadIntegral.Code
import M0.Runtime.LowerHex.Link

/-! Link the dispatch path and its two callers to the M0 layout.
Console.reservedCode checks all the decoded sites against the ELF. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped

set_option maxRecDepth 65536
set_option maxHeartbeats 5800000

def integralLayout : PadIntegral.Layout :=
  ⟨hexLayout.pad,KA.fmtPrefix,writerPC,relative (rv_pc% KA.fmtIntegral [74]) KA.fmtPrefix⟩

def hexReturn := rv_next% digitsPC [21]

def integralCode : PadIntegral.Code where
  enter := rv_sites% KA.formatSnapshot [integralLayout.entry,(rv_pc% KA.fmtIntegral [28])]
  call := rv_sites% KA.formatSnapshot [(rv_pc% KA.fmtIntegral [64]),(rv_pc% KA.fmtIntegral [76])]
  helper := rv_sites% KA.formatSnapshot [integralLayout.helper,(rv_pc% KA.fmtPrefix [12])] ++
    rv_sites% KA.formatSnapshot [(rv_pc% KA.fmtPrefix [19]),(rv_pc% KA.fmtPrefix [20])] ++
    rv_sites% KA.formatSnapshot [(rv_pc% KA.fmtPrefix [31]),(rv_pc% KA.fmtPrefix [39])]
  finish := rv_sites% KA.formatSnapshot [(rv_pc% KA.fmtIntegral [76]),(rv_pc% KA.fmtIntegral [77])] ++
    rv_sites% KA.formatSnapshot [(rv_pc% KA.fmtIntegral [133]),(rv_pc% KA.fmtIntegral [152])]

theorem integralLinked : PadIntegral.Linked integralLayout integralCode := by
  constructor <;> kernel_rfl

def hexExit : List Site := rv_sites% KA.formatSnapshot [hexReturn,rv_next% hexReturn [3]]
def toDots : List Site := rv_sites% KA.formatSnapshot [rv_next% rangePC [19],rv_next% rangePC [20]] ++
  rv_sites% KA.formatSnapshot [rv_next% rangePC [25],rv_next% rangePC [32]]
def toRangeEnd : List Site := rv_sites% KA.formatSnapshot [rv_next% rangePC [32],rv_next% rangePC [33]] ++
  rv_sites% KA.formatSnapshot [rv_next% rangePC [39],rv_next% rangePC [43]] ++
  rv_sites% KA.formatSnapshot [rv_next% rangePC [52],rv_next% rangePC [59]]

def integralPath := integralCode.sites ++ (hexExit ++ (toDots ++ toRangeEnd))

end M0.Runtime.Format.Console
