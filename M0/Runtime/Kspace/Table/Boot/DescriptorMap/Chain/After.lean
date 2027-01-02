import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Allocate
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Waiting.Fill

/-! Run the newly allocated child starting with the restored parent
count and preserve all older descriptor locks. The result is again
a boundary, indexed by the two advanced address cursors. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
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

open DirectMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

open Install.Series (Span)
open Install.Leaf (cursorBase)
open PadIntegral (Read)
variable {root addr : PAddr} {m o : Memory} {j k : Nat}

variable {c : Chunk}

structure Filling (img : Image) (b : BootConfig) (u : State) (a root child word : PAddr)
    (inv : Cached.Inventory) (k : Nat) : Prop where
  anchor : Anchor b u.mem root
  range : CursorRange b u.mem
  count : Word u.mem (Slot.pa b root 0) 2 (BitVec.ofNat 16 k)
  leaf : Header b u.mem child 1
  stock : Stock img b u.mem inv.pending.reverse inv.count word a
  usable : Cached.Usable b a inv
  away : root ∉ inv.pending.reverse
  distinct : child ∉ inv.pending.reverse
  waiting : Waiting b u.mem a child inv

theorem Begun.filling (h : Begun img b s u a root word inv c k)
    (effect : Descend.Change b s u root inv (BitVec.ofNat 16 k)) :
    Filling img b u a root (Attach.fresh inv) word (Attach.spent inv) (k+1) :=
  ⟨h.anchor,h.stable.range,by rw [BitVec.ofNat_add]; exact effect.count,
    ⟨h.supply.held,h.supply.mapped⟩,h.supply.stock,h.supply.usable,h.away,h.supply.away,h.supply.waiting⟩

theorem Begun.prepared (h : Begun img b s u a root word inv c k) (ok : Chunk.Valid b c)
    (sent : Sent s c) :
    Install.Series.Prepared b (c.request (Attach.fresh inv) word) u 0 := by
  let q := c.request (Attach.fresh inv) word
  have pa : q.target 0 = c.pa := (Install.Series.zero _ _).1
  have va : q.address 0 = c.va := (Install.Series.zero _ _).1
  have len : q.bytes 0 = c.bytes := (Install.Series.zero _ _).2
  have endAt : q.stop = descriptorEnd b := ok.limit
  change Install.Series.Prepared b q u 0
  refine ⟨?_,?_,?_,?_,h.regs.gp⟩
  · rw [pa,va,Install.Series.Request.index,Nat.zero_add]
    have fit := ok.span.encodes ok.top (i := 0) ok.span.nonempty
    rw [(Install.Series.zero _ _).1] at fit
    exact h.input rfl fit.guard
  · obtain ⟨v,call⟩ := sent
    rw [pa,va,len]
    exact ⟨s,v,call,h.stable.saved⟩
  · rw [endAt]; exact h.stable.range.stop
  have current := h.stable.current
  rw [ok.locked] at current
  exact current

theorem Filed.range (h : Filed b c u v child word) (old : CursorRange b u.mem)
    (ok : Chunk.Valid b c) : CursorRange b v.mem := by
  have lo : (c.request child word).page = .base := rfl
  have endAt : (c.request child word).stop = descriptorEnd b := ok.limit
  refine ⟨h.frame.keep old.token (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_,
    h.frame.keep old.location (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_,
    h.frame.beginAt old.position,?_⟩
  · rw [lo]; decide +kernel
  · rw [lo]; decide +kernel
  rw [← endAt]
  exact h.after.fields.stop

theorem Filling.retain (before : Filling img b u a root child word inv k)
    (h : Filed b c u v child word) (p : Plan b) (ok : Chunk.Valid b c) :
    Word v.mem (Slot.pa b root 0) 2 (BitVec.ofNat 16 k) := by
  have high := before.anchor.original.held
  have low := before.leaf.held
  have diff : child ≠ root := by
    intro eq
    subst child
    have level := high.level
    rw [ok.locked] at level
    have bad := (Prod.mk.inj (Option.some.inj (level.symm.trans low.level))).1
    contradiction
  have sep := AllocEntry.Success.slotsApart p high.frame low.frame diff
  apply h.frame.edits.headers before.count (Nat.le_trans Cursor.Dfs.Root.stackBelow
    (high.frame.afterDataAt p 0 (by decide)))
  change apart (Slot.pa b child 0) 2 (Slot.pa b root 0) 2
  unfold apart at sep ⊢
  omega

theorem Filling.after (before : Filling img b u a root child word inv k)
    (h : Filed b c u v child word) (p : Plan b) (small : Cursor.wide b.limit = false)
    (ok : Chunk.Valid b c) {prior : Cached.Inventory} (old : Waiting b o a root prior)
    (spent : inv = Cached.spend prior 1) : Boundary img b v a root word inv c.advance k := by
  subst inv
  have leaf := before.leaf.held.frame
  have le : (c.request child word).page.tag ≤ (livePage b).tag := by
    rw [ok.locked]
    change Page.base.tag ≤ (Page.large .second).tag
    decide +kernel
  exact ⟨h.after.iterated,h.after.gp,
    afterAnchor h p small before.anchor leaf ok.locked.symm ok.limit le,
    Filed.range h before.range ok,before.retain h p ok,
    h.frame.edits.stock p leaf before.distinct before.stock,before.usable,before.away,
    (before.waiting.usingPage p leaf rfl h.frame).previous old,Filed.returning h ok⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
