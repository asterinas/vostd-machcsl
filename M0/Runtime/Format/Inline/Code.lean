import M0.Runtime.Format.Code

/-! The odd-argument branch of `core::fmt::write` ends in a tail call
to the selected writer. The prologue and writer already have code rows. -/
namespace M0.Runtime.Format.Console.Inline
open MachCSL LeanRV64D M0.Early M0.Mapped

set_option maxRecDepth 65536

def start := KA.fmtWrite + 0x16e
def snapshot : Binary.Snapshot :=
  [⟨start.toNat,40,0x4501830261656ce27c027ba27b427ae26a0669a6694664e6740670a6862285b2854a80050184b303⟩]

def sites : List Site := rv_sites% snapshot [start,KA.fmtWrite+0x194]
def rows := Early.code sites

theorem count : rows.length = 18 := by kernel_rfl

end M0.Runtime.Format.Console.Inline
