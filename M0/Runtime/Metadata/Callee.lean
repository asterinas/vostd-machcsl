import M0.Runtime.Metadata.Callee.Frame

/-! Common prologue of the segment constructors and the OSDK frame
allocator. A 128-byte frame holds ra and s0 through s11 in the top
104 bytes. Prove the decoded prologue at any caller SP satisfying the
static stack checks. -/
namespace M0.Runtime.Metadata.Callee
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
abbrev slots := Frame.slots 128
abbrev pushOps := Frame.pushOps 128
abbrev writes := Frame.writes 128
abbrev pushed := Frame.pushed 128
abbrev locations := Frame.locations 128
abbrev Layout := Frame.Layout 128

def Saved := Frame.Saved 128

variable {s : State} {sp pc : PAddr}

theorem run {xs : List Site} (decoded : xs.map Site.instruction = pushOps pc)
    (ptr : s.regs.get 2 + (-128) = sp) (space : Walk.StackSpace s.mem) (layout : Layout sp) :
    Early.run pc s xs imageBank = some (pc+28,pushed sp s) :=
  Frame.run (size := 128) decoded ptr space layout

theorem footprint (s : State) (layout : Layout sp) :
    Writes s.mem (pushed sp s).mem (physical (sp+24)) 104 :=
  Frame.footprint s layout

theorem saved (space : Walk.StackSpace s.mem) (layout : Layout sp) :
    Saved sp s.regs (pushed sp s).mem :=
  Frame.saved (s := s) space layout

end M0.Runtime.Metadata.Callee
