import M0.DeviceTree.ISA.FeatureState
import M0.Runtime.Reloc.GlobalsBoot
import M0.DeviceTree.ISA.IsaBegin
import M0.DeviceTree.ISA.Probe

/-! A certificate depends on the two files and the number of enabled
CPU nodes. The firmware reservation, physical DTB placement, board
capacity and boot hart can all be instantiated afterwards. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Certificate (img : Image) (dt : File) (harts : Nat) where
  args : Nat
  memoryBlocks : Nat
  reserved : Nat
  initrd : Nat
  features : Nat
  route : Child.Route
  chosen : Args.Verified img dt args
  ram : Discover.check img dt memoryBlocks = true
  tables : Reserve.Verified img dt reserved initrd
  globals : Globals.imageOK img = true
  probe : Feature.Verified img dt features
  cpus : route.valid img dt harts = true

namespace Certificate

variable {img : Image} {dt : File} {harts : Nat} (c : Certificate img dt harts)

def regionCount := Input.regionBlocks c.args c.memoryBlocks c.reserved c.initrd
def probeBlocks := 2+c.features+9

include c in
theorem header : Fdt.word dt (Fdt.word dt 8) ≠ 4 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c.cpus).2).1

end Certificate

namespace Feature

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) (c : Certificate img dt i.config.harts)

theorem ready (h : Geometry.Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) :
    ∃ s t u, i.AtExtension img c.regionCount s ∧ Discover.Published img pa dt s.mem ∧
      Globals i.config s.mem ∧ program.run i.config.ram KA.extensionInit s (2+c.features) =
        some (IsaExit.pc,u) ∧ IsaBegin.Result s t ∧ Result t u ∧ IsaExit.Source i.config u := by
  obtain ⟨s,old,pub,init⟩ := i.extensionGlobals h ok mapped c.header c.chosen c.ram
    c.tables c.globals
  obtain ⟨t,first,beginning⟩ := IsaBegin.run (i.plan h) old init.tree
  obtain ⟨u,middle,loop⟩ := execute h ok mapped c.header old pub beginning c.probe
  exact ⟨s,t,u,old,pub,init,Replay.Program.chain first middle,beginning,loop,
    source old init beginning loop middle⟩

end Feature

end M0.Runtime.Reloc
