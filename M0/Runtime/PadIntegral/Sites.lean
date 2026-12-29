import M0.Runtime.PadIntegral.Code
import M0.Runtime.LowerHex.Link

/-! Link the dispatch path and its two callers to the M0 layout.
Console.reservedCode checks all the decoded sites against the ELF. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped

set_option maxRecDepth 65536
set_option maxHeartbeats 5800000

def integralLayout : PadIntegral.Layout :=
  ⟨hexLayout.pad,KA.fmtPrefix,writerPC,relative (hexLayout.pad+0xdc) KA.fmtPrefix⟩

def hexReturn := digitsPC + 64

def integralCode : PadIntegral.Code where
  enter := rv_sites% KA.formatSnapshot [integralLayout.entry,integralLayout.entry+0x46]
  call := rv_sites% KA.formatSnapshot [integralLayout.entry+0xc0,integralLayout.entry+0xe4]
  helper := rv_sites% KA.formatSnapshot [integralLayout.helper,integralLayout.helper+0x1a] ++
    rv_sites% KA.formatSnapshot [integralLayout.helper+0x2a,integralLayout.helper+0x2c] ++
    rv_sites% KA.formatSnapshot [integralLayout.helper+0x44,integralLayout.helper+0x54]
  finish := rv_sites% KA.formatSnapshot [integralLayout.entry+0xe4,integralLayout.entry+0xe6] ++
    rv_sites% KA.formatSnapshot [integralLayout.entry+0x188,integralLayout.entry+0x1b0]

theorem integralLinked : PadIntegral.Linked integralLayout integralCode := by
  constructor <;> kernel_rfl

def hexExit : List Site := rv_sites% KA.formatSnapshot [hexReturn,hexReturn+6]
def toDots : List Site := rv_sites% KA.formatSnapshot [rangePC+0x34,rangePC+0x36] ++
  rv_sites% KA.formatSnapshot [rangePC+0x44,rangePC+0x56]
def toRangeEnd : List Site := rv_sites% KA.formatSnapshot [rangePC+0x56,rangePC+0x58] ++
  rv_sites% KA.formatSnapshot [rangePC+0x64,rangePC+0x72] ++
  rv_sites% KA.formatSnapshot [rangePC+0x8a,rangePC+0x9c]

def integralPath := integralCode.sites ++ (hexExit ++ (toDots ++ toRangeEnd))

end M0.Runtime.Format.Console
