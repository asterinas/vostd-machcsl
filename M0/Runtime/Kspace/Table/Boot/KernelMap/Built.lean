import M0.Runtime.Kspace.Table.Boot.KernelMap.Finish
import M0.Runtime.Kspace.Table.Cursor.New.Locked.Link
import M0.Runtime.Kspace.Table.Cursor.New.Return.Client

/-! No descendants of a level-one table need locking. Preserve the
active page and residual inventory across the constructor's writes. -/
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

def guard := Cursor.New.Pack.Guard.atIndex 0

structure Active (img : Image) (b : BootConfig) (m : Memory) (a word : PAddr)
    (inv : Cached.Inventory) : Prop extends Budget img b m a (leaf inv) word (remaining inv) where
  held : Cursor.Lock.HeldAt b m (leaf inv) 1
  count : Word m (Slot.pa b (leaf inv) 0) 2 0

theorem Active.stack {m n : Memory} {q : PAddr} {k : Nat} (h : Active img b m a word inv)
    (p : Plan b) (edit : Writes m n q k) (high : q.toNat + k ≤ initStackPA.toNat + initStackSize) :
    Active img b n a word inv := by
  have below := Nat.le_trans high Cursor.Dfs.Root.stackBelow
  exact ⟨⟨h.stock.stack p edit (Nat.le_trans high (by decide +kernel)),h.usable,h.away,h.mapped⟩,
    h.held.keep p edit high,edit.keep h.count (.inl (Nat.le_trans below
      (h.held.frame.afterDataAt p 0 (by decide))))⟩

theorem Locked.ready (h : Locked img b t w a child word f inv) :
    Cursor.New.Locked.Ready b w (leaf inv) cursorDepth location KA.kernelBase stop guard := by
  obtain ⟨_,_,probe,_,two⟩ := h.trace
  exact ⟨probe.request.layout,by decide +kernel,two.stack,two.interval.start,
    two.descriptor,two.locals,two.space,two.held,.inl rfl⟩

structure Built (img : Image) (b : BootConfig) (t z : State) (a child word : PAddr)
    (f : Bytes) (inv : Cached.Inventory) : Prop extends Active img b z.mem a word inv where
  trace : ∃ w, Locked img b t w a child word f inv ∧
    Cursor.New.Locked.Post b w z (leaf inv) cursorDepth location KA.kernelBase stop guard t.regs
  gp : z.regs.get 3 = KA.cpuLocal

theorem Built.out (h : Built img b t z a child word f inv) :
    ∃ v, Cursor.New.Return.PostAt v z t.regs cursorDepth location KA.kernelBase stop guard.level := by
  obtain ⟨_,_,post⟩ := h.trace
  obtain ⟨_,_,v,_,_,_,out⟩ := post.trace
  exact ⟨v,out⟩

theorem Built.object (h : Built img b t z a child word f inv) :
    Cursor.New.Return.ObjectAt z.mem (leaf inv) cursorDepth location KA.kernelBase stop guard := by
  obtain ⟨_,_,post⟩ := h.trace
  obtain ⟨_,_,_,_,_,pack,out⟩ := post.trace
  exact out.objectAt pack

theorem Locked.built (h : Locked img b t w a child word f inv) (p : Plan b)
    (gp : t.regs.get 3 = KA.cpuLocal)
    (post : Cursor.New.Locked.Post b w z (leaf inv) cursorDepth location KA.kernelBase stop guard t.regs) :
    Built img b t z a child word f inv := by
  obtain ⟨_,_,_,sent,dfs,pack,out⟩ := post.trace
  have live : Active img b w.mem a word inv := ⟨h.rest,h.held.1,h.held.2⟩
  have before := (live.stack p sent.writes (by decide +kernel)).stack p dfs.writes (by decide +kernel)
  have after := (before.stack p pack.writes (by decide +kernel)).stack p out.writes (by decide +kernel)
  have r := dfs.restored.gp.trans (sent.gp.trans (h.gp.trans gp))
  exact ⟨after,⟨w,h,post⟩,out.gp.trans ((pack.keeps 3 (by decide)).trans r)⟩

end M0.Runtime.Kspace.Table.Boot.KernelMap
