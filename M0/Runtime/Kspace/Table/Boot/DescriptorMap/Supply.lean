import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Waiting.Seed
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Traverse

/-! The cursor will need a locked zero-count node and may need
more child tables. Track the exact remaining cache through both
choices of guard and through the iterator calls. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

structure Supply (img : Image) (b : BootConfig) (m : Memory) (a child word : PAddr)
    (g : Pack.Guard) (inv : Cached.Inventory) (needed : Nat := 3) (entries : BitVec 16 := 0) : Prop where
  held : Cursor.Lock.HeldAt b m child (g.level.setWidth 8)
  count : Word m (Slot.pa b child 0) 2 entries
  mapped : Memset.Region b.ram child 4096
  stock : Stock img b m inv.pending.reverse inv.count word a
  usable : Cached.Usable b a inv
  away : child ∉ inv.pending.reverse
  enough : needed ≤ inv.pending.length
  waiting : Waiting b m a child inv

theorem Supply.resize {old needed} {m : Memory} {n} (h : Supply img b m a child word g inv old n)
    (le : needed ≤ inv.pending.length) : Supply img b m a child word g inv needed n :=
  ⟨h.held,h.count,h.mapped,h.stock,h.usable,h.away,le,h.waiting⟩

theorem Supply.stack {needed entries} {m n : Memory} {q : PAddr} {k : Nat}
    (h : Supply img b m a child word g inv needed entries) (p : Plan b)
    (write : Writes m n q k) (high : q.toNat + k ≤ initStackPA.toNat + initStackSize)
    (gap : apart q k (physical (Stack.addr cursorDepth)) 8 := by decide +kernel) :
    Supply img b n a child word g inv needed entries := by
  have below := Nat.le_trans high Cursor.Dfs.Root.stackBelow
  exact ⟨h.held.keep p write high,write.keep h.count (.inl (Nat.le_trans below
    (h.held.frame.afterDataAt p 0 (by decide)))),h.mapped,
    h.stock.stack p write (Nat.le_trans high (by decide +kernel)),h.usable,h.away,h.enough,
    h.waiting.stack p write high gap⟩

theorem Scanned.supply (h : Scanned b t v (t.regs.get 9) y) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (before : Probed img b s t r a x word) :
    Supply img b v.mem a (t.regs.get 9) word (Pack.directGuard b.limit) (reserve b r a) := by
  obtain ⟨u,post,_,write⟩ := h.trace
  obtain ⟨m,lock,save⟩ := post.edits
  obtain ⟨stock,_,away,_⟩ := before.resources p cov small
  have frame := h.ready.frame
  have pos := Cursor.Lock.fieldAt p frame
  have left := stock.descriptor p frame away lock (by omega) (by omega)
  have gap := Nat.le_trans Cursor.Dfs.Root.stackBelow (frame.afterDataAt p 0 (by decide))
  obtain ⟨_,pre,_⟩ := before.trace
  have pending := before.waiting p cov small
  have idle : Waiting b m a (t.regs.get 9) (reserve b r a) := by
    refine pending.same (lock.keep pending.root (.inr (Nat.le_trans (by decide +kernel)
      (Cursor.Lock.high p frame)))) ?_
    intro q ne page
    exact page.descriptor p frame (Ne.symm ne) lock (by omega) (by omega)
  have fresh : Supply img b u.mem a (t.regs.get 9) word (Pack.directGuard b.limit) (reserve b r a) :=
    ⟨(post.held p h.ready).toHeldAt,save.keep (lock.keep before.page.2.1 (.inr (by omega)))
      (.inl (Nat.le_trans (by decide +kernel) gap)),before.page.2.2,
      left.stack p save (by decide +kernel),pre.usable small,away,
      Nat.le_trans (by decide) (reserveSize b r a),idle.stack p save (by decide +kernel)⟩
  exact fresh.stack p write (by decide +kernel)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
