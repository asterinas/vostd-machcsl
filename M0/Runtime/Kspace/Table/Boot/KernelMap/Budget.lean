import M0.Runtime.Kspace.Table.Boot.KernelMap.Request
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Attach.Proof

/-! Reuse the inventory at the end of descriptor mapping. Splitting
one pending frame preserves all entries needed for the second descent. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DescriptorMap.Regions (kernelLength)
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u z : State} {a child : PAddr} {f : Bytes}
open DescriptorMap
open DescriptorMap.Attach (spent fresh)
open DescriptorMap.Regions (location)
open Linear Linear.Fill

variable {v w : State} {img : Image} {word : PAddr} {inv : Cached.Inventory} {real : BootImage}

structure Budget (img : Image) (b : BootConfig) (m : Memory) (a child word : PAddr)
    (inv : Cached.Inventory) : Prop where
  stock : Stock img b m inv.pending.reverse inv.count word a
  usable : Cached.Usable b a inv
  away : child ∉ inv.pending.reverse
  mapped : Memset.Region b.ram child 4096

theorem Budget.atProbe (h : Budget img b t.mem a child word inv) (p : Plan b)
    (probe : Probed t z a child f) : Budget img b z.mem a child word inv :=
  ⟨h.stock.stack p probe.writes (by decide +kernel),h.usable,h.away,h.mapped⟩

theorem Budget.input (h : Budget img b t.mem a child word inv)
    (gp : t.regs.get 3 = KA.cpuLocal) (enough : 1 ≤ inv.pending.length) :
    Allocate.Inputs img b a t child (fresh inv) inv.count word (spent inv).pending.reverse := by
  obtain ⟨one,away⟩ := Attach.freshAt h.usable enough
  have stock := h.stock
  have outside := h.away
  rw [(Attach.split enough).1,List.reverse_cons] at stock outside
  exact ⟨gp,h.mapped,one.2.1,stock,outside,away⟩

theorem Budget.rest (h : Budget img b t.mem a child word inv)
    (enough : 1 ≤ inv.pending.length)
    (stock : Stock img b z.mem (spent inv).pending.reverse (inv.count-4096) word a) :
    Budget img b z.mem a (fresh inv) word (spent inv) := by
  obtain ⟨one,outside⟩ := Attach.freshAt h.usable enough
  exact ⟨by rw [(Attach.split enough).2.2]; exact stock,h.usable.spend 1,outside,one.2.1⟩

theorem enoughAfter (enough : 2 ≤ inv.pending.length) : 1 ≤ (spent inv).pending.length := by
  rw [(Attach.split (inv := inv) (by omega)).1,List.length_cons] at enough
  omega

def parentPage (inv : Cached.Inventory) := Allocate.installed 510 (fresh inv)
def middlePage (inv : Cached.Inventory) := Allocate.installed 1 (fresh (spent inv))
def leaf (inv : Cached.Inventory) := fresh (spent inv)
def remaining (inv : Cached.Inventory) := spent (spent inv)

abbrev First (img : Image) (b : BootConfig) (owner : PAddr) (z v : State) (child word : PAddr)
    (inv : Cached.Inventory) :=
  Allocate.Survey img b owner z v child (fresh inv) (inv.count-4096) word 2 1 cursorDepth
    location KA.kernelBase stop (spent inv).pending.reverse true

abbrev Last (img : Image) (b : BootConfig) (owner : PAddr) (v w : State) (word : PAddr)
    (inv : Cached.Inventory) :=
  Allocate.Survey img b owner v w (fresh inv) (leaf inv) ((spent inv).count-4096) word 1 1 cursorDepth
    location KA.kernelBase stop (remaining inv).pending.reverse false

structure Locked (img : Image) (b : BootConfig) (t w : State) (a child word : PAddr)
    (f : Bytes) (inv : Cached.Inventory) : Prop where
  trace : ∃ z v, Probed t z a child f ∧ First img b a z v child word inv ∧ Last img b a v w word inv
  rest : Budget img b w.mem a (leaf inv) word (remaining inv)

theorem Locked.gp (h : Locked img b t w a child word f inv) : w.regs.get 3 = t.regs.get 3 := by
  obtain ⟨_,_,probe,one,two⟩ := h.trace
  exact two.gp.trans (one.gp.trans probe.gp)

theorem Locked.saved (h : Locked img b t w a child word f inv) :
    Callee.Frame.Saved Cursor.New.sizeBytes (Cursor.New.sp cursorDepth) t.regs w.mem := by
  obtain ⟨_,_,probe,one,two⟩ := h.trace
  exact two.saved (one.saved probe.saved)

theorem Locked.held (h : Locked img b t w a child word f inv) :
    Cursor.Lock.HeldAt b w.mem (leaf inv) 1 ∧ Word w.mem (Slot.pa b (leaf inv) 0) 2 0 := by
  obtain ⟨_,_,_,_,two⟩ := h.trace
  exact ⟨two.held,two.count⟩

end M0.Runtime.Kspace.Table.Boot.KernelMap
