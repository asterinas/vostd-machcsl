import M0.Runtime.Format.Code

/-! The odd-argument branch of `core::fmt::write` ends in a tail call
to the selected writer. The prologue and writer already have code rows. -/
namespace M0.Runtime.Format.Console.Inline
open MachCSL LeanRV64D M0.Early M0.Mapped

set_option maxRecDepth 65536

abbrev start := inlinePC
def sites : List Site := rv_sites% KA.formatSnapshot [start,(rv_pc% KA.fmtWrite [150])]
def rows := Early.code sites

theorem count : rows.length = 18 := by kernel_rfl

end M0.Runtime.Format.Console.Inline
