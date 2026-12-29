import M0.Runtime.FrameAllocator.Probe.Code

/-! Two additional instructions when the current list already has an
ID. Equality would start a merge. A different tag jumps to insertion. -/
namespace M0.Runtime.FrameAllocator.Probe.Existing
open MachCSL M0.Early

def window : Binary.Snapshot :=
  [⟨comparePC.toNat,8,0x8617a8a502c58163⟩]
def compare := rv_sites% window [comparePC,ListId.entry .probe]
def rows := code compare

def route (b : BootConfig) (lo : PAddr) (k : Nat) :=
  if assigned b lo k then trace b lo k ++ rows else trace b lo k

end M0.Runtime.FrameAllocator.Probe.Existing
