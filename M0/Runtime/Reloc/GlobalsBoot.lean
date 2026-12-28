import M0.Runtime.Reloc.GlobalsFrame
import M0.DeviceTree.Memory.Regions

/-! Recover the complete set of allocator, logger and processor globals
at the ISA entry from initial memory. Each stage supplies a frame rule
for words outside its own stack and table writes. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early Geometry Reloc

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) {img : Image} {n x y search : Nat}

theorem extensionGlobals (h : Suitable i.config) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt search = true)
    (tables : Reserve.Verified img dt x y) (image : Reloc.Globals.imageOK img = true) :
    ∃ t, i.AtExtension img (regionBlocks n search x y) t ∧
      Discover.Published img pa dt t.mem ∧ Reloc.Globals i.config t.mem := by
  obtain ⟨s,atMem⟩ := i.atMemory h ok mapped hn trace
  obtain ⟨st,origin⟩ := atMem.origin
  obtain ⟨r,_,reservations,ram⟩ := i.ramFromMemoryFrame h ok mapped hn atMem cert
  obtain ⟨bound,⟨_,lookup,empty⟩,_,check,absent⟩ := tables
  obtain ⟨v,openMap,ready,setup⟩ := Reserve.prepareFrame i (i.plan h) ok reservations bound
  obtain ⟨w,first,init,kernel⟩ := Reserve.kernelFrame i h ok mapped hn ready lookup empty
  obtain ⟨t,last,m,d,sep,pub,finish⟩ := Reserve.publishFrame i h ok mapped hn init check absent
  have path := Replay.Program.chain (Replay.Program.chain openMap first) last
  have space := reservations.space.transport (Allocation.runShape path)
  have published := Reloc.Globals.preserved pub sep (Reserve.top ok) d
  refine ⟨t,⟨Replay.Program.chain reservations.reached path,space,
    d.stack,d.link,d.gp,d.info,d.caller,d.outer,d.status,d.regions⟩,published,
    Reloc.Globals.assemble i space.sep published ((Reloc.Globals.atArgs i h image st).move ?_) image⟩
  intro a k z old safe
  obtain ⟨parser,far,decode,map,collect,bridge⟩ := safe
  have atRAM := ram (origin.keep old parser) far decode
  have atInit := kernel (setup atRAM map) far collect
  exact d.keep (finish atInit far) bridge

end M0.Runtime.Input
