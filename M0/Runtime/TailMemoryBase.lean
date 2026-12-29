import M0.DeviceTree.Find
import M0.Runtime.Init.Processors.Request
import M0.Memory.Regions.Geometry

/-! Physical ownership for execution from find_node onward. The lower
stack, the CPU-local image and the storage for AP copies extend the
live parser state. All previously written bytes retain their values. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI M0.Mapped M0.Rust.PostFdt M0.Early
open M0.Regions.Normalize

namespace Tail

def deepPA := KA.stackTop - 0x10000
def deepSize := initStackPA.toNat - deepPA.toNat

/-- The two counters can precede the bootstrap hart slot and serial port.
Reserve their own range to avoid claiming any already-written bytes. -/
def countersPA := KA.highPA KA.numCpus
def countersSize := (KA.highPA KA.listId).toNat + 8 - countersPA.toNat

def dataPA := KA.highPA KA.logObject
def dataSize := Bss.startPA.toNat - dataPA.toNat

/-- The CPU-local template is copied in page units. The last partial
doubleword in the ELF and the following padding occupy one span. -/
def layout (img : Image) :=
  img.dataLayout deepPA deepSize true &&
  img.dataLayout countersPA countersSize true &&
  img.dataLayout dataPA (KA.cpuLocal.toNat - KA.logObject.toNat) true &&
  img.dataLayout (KA.highPA KA.cpuLocal) (KA.cpuLocalEnd.toNat - KA.cpuLocal.toNat) true

def apPA := BitVec.ofNat 64 (KA.linked.physBase.toNat +
  RegionLayout.pageBytes (KA.bssEnd - KA.kernelBase).toNat)
def apSize (b : BootConfig) := Processors.Request.bytesFor b.harts +
  (b.harts - 1) * RegionLayout.pageBytes (KA.cpuLocalEnd.toNat - KA.cpuLocal.toNat)

def fromImage (img : Image) (a : PAddr) : Bytes := fun j => img.boot.byte (a.toNat + j)
def fromWords (f : WordArray) : Bytes := fun j => nthByte (n := 8) (f (j / 8)) (j % 8)

def beforeOnce := globalPA.toNat - Bss.startPA.toNat
def afterOnce := earlyPA.toNat - (oncePA + 8).toNat
def afterEarly := Bss.endPA.toNat - (earlyPA + 4).toNat

def takeData (r : FreeRAM) :=
  ((r.takeRange deepPA deepSize).takeRange dataPA dataSize).takeRange countersPA countersSize

end Tail

def afterFind (r : FreeRAM) := (afterCall r.takePostFdt).takeRows Find.code

/-- A constant pool for checking executable windows below the end of BSS.
The concrete pool also excludes the DTB and the early AP allocations. -/
def tailStatic := Tail.takeData (afterFind parserRAM.takeSbi.takeParser)

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

def tailPool : FreeRAM :=
  (Tail.takeData (afterFind (onceRAM pa dt))).takeRange Tail.apPA (Tail.apSize i.config)

def tailOK (img : Image) : Bool :=
  Tail.layout img && decide (i.config.kernelFloor ≤ Tail.deepPA.toNat) &&
  decide (Tail.apPA.toNat + Tail.apSize i.config ≤ pa.toNat)

/-- Keep all stack slots, including the unknown saved caller registers.
The two halves of the published status doubleword are joined for the
page-sized AP copy. No read from the ELF is used to reconstruct BSS. -/
def tailBody (img : Image) (ra : PAddr) (r q : RegMap) : Memory :=
  [⟨initStackPA, initStackSize, Find.stack img pa dt r⟩,
   ⟨pa, dt.size, Dtb.byte dt⟩,
   ⟨initRoPA, initRoSize, roBytes img⟩,
   ⟨globalPA, 56, Tail.fromWords (record pa dt)⟩,
   ⟨Tail.deepPA, Tail.deepSize, Tail.fromImage img Tail.deepPA⟩,
   ⟨oncePA, 8, nthByte (n := 8) 2⟩,
   ⟨oncePA + 8, Tail.afterOnce, fun _ => 0⟩,
   ⟨earlyPA, 4, nthByte (n := 4) 1⟩,
   ⟨earlyPA + 4, Tail.afterEarly, fun _ => 0⟩,
   ⟨Bss.startPA, Tail.beforeOnce, fun _ => 0⟩,
   ⟨Tail.dataPA, Tail.dataSize, Tail.fromImage img Tail.dataPA⟩,
   ⟨Tail.apPA, Tail.apSize i.config, Tail.fromImage img Tail.apPA⟩,
   ⟨Rust.serialPA, 4, nthByte (n := 4) 2⟩,
   ⟨KA.highPA KA.loadedOffset, 8, nthByte (n := 8) 0xffffffff00000000⟩,
   ⟨savePA, 72, Tail.fromWords (Rust.PostFdt.saved q)⟩,
   ⟨savePA + 72, 16, Tail.fromWords (outer q)⟩,
   ⟨KA.stackTop - 0x80, 8, nthByte (n := 8) pa⟩,
   ⟨copyPA, 56, Tail.fromWords (record pa dt)⟩,
   ⟨Rust.Fdt.resultPA, 56, Tail.fromWords (record pa dt)⟩,
   ⟨KA.stackTop - 8, 8, nthByte (n := 8) ra⟩,
   ⟨Tail.countersPA, Tail.countersSize, Tail.fromImage img Tail.countersPA⟩]

/-- Keep the saved hart ID as the final span. Successful accesses to
the preceding memory then lift to every value of this slot. -/
def hartSpan (hid : Nat) : Span :=
  ⟨Rust.hartPA, 4, nthByte (n := 4) (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 hid))⟩

def tailSpans (img : Image) (ra : PAddr) (r q : RegMap) : Memory :=
  i.tailBody img ra r q ++ [hartSpan (i.hart k).val]

def tailMem (img : Image) (f : RegFile) (r old : RegMap) : Memory :=
  i.tailSpans k img (f .x1) r (Rust.Fdt.returnRegs (Rust.fdtRegsAt pa old) (Dtb.byte dt))

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def tailFrame (img : Image) (f : RegFile) (rest : IProp GF) : IProp GF := iprop%
  windows img rows ∗ windows img Chosen.code ∗ windows img Find.code ∗
  Bare.cells Bare.after [(KA.fallbackL3 + 0xff0, kPtr KA.l2PPN)] ∗
  bytesPointsTo KA.rootPageTable 8 (DFrac.own 1) (bootLeaf 0) ∗
  Sbi.trap (i.hart k) (f .mtvec) ∗ rest

end M0.Runtime.Input
