import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Span

/-! At the next mapping call the child guard has been consumed.
The outer table may already have other populated slots. -/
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

structure Returning (b : BootConfig) (s : State) (c : Chunk) : Prop where
  fields : DirectMap.Enter.CursorFields s.mem cursorDepth c.va (descriptorEnd b)
    (.large .second) (livePage b)
  gap : Descend.Gap s.mem .second

/-- State after an equal-sized run. A zero byte count needs only the
top guard for destruction. A live iterator can enter the next table. -/
structure Boundary (img : Image) (b : BootConfig) (v : State) (a root word : PAddr)
    (inv : Cached.Inventory) (c : Chunk) (k : Nat) : Prop where
  iterated : ∃ z, Largest.Next.Iterated z v cursorDepth c.pa c.va c.bytes
  gp : v.regs.get 3 = KA.cpuLocal
  anchor : Anchor b v.mem root
  range : CursorRange b v.mem
  count : Word v.mem (Slot.pa b root 0) 2 (BitVec.ofNat 16 k)
  stock : Stock img b v.mem inv.pending.reverse inv.count word a
  usable : Cached.Usable b a inv
  away : root ∉ inv.pending.reverse
  waiting : Waiting b v.mem a root inv
  more : c.bytes ≠ 0 → Returning b v c

abbrev Sent (s : State) (c : Chunk) :=
  ∃ z, Largest.Next.Post z s cursorDepth c.pa c.va c.bytes

abbrev Inside (s t : State) (b : BootConfig) (c : Chunk) :=
  DirectMap.Enter.CursorPost s t cursorDepth c.pa c.va (descriptorEnd b)
    .base (.large .second) (livePage b)

abbrev Begun (img : Image) (b : BootConfig) (t u : State) (a root word : PAddr)
    (inv : Cached.Inventory) (c : Chunk) (k : Nat) :=
  Descend.Finished img b t u root a root word inv .second (c.aim k) 0

abbrev Filed (b : BootConfig) (c : Chunk) (u v : State) (child word : PAddr) :=
  Install.Series.Result b (c.request child word) u v c.count

theorem Chunk.Valid.positive (h : Chunk.Valid b c) : c.bytes ≠ 0 := by
  have size := (Page.fits_iff.mp h.span.fit).1
  intro eq
  rw [eq] at size
  exact (by decide : ¬4096 ≤ 0) size

theorem Boundary.nextCall (h : Boundary img b s a root word inv c k) (ok : Chunk.Valid b c) :
    Sent s c := by
  obtain ⟨u,iter⟩ := h.iterated
  exact ⟨u,iter.again ok.positive⟩

theorem Boundary.enter (h : Boundary img b s a root word inv c k) (ok : Chunk.Valid b c) :
    DirectMap.Enter.CursorInput s cursorDepth c.pa c.va (descriptorEnd b)
      .base (.large .second) (livePage b) := by
  obtain ⟨_,call⟩ := h.nextCall ok
  obtain ⟨_,_,sent,_⟩ := call.trace
  rw [ok.span.first] at sent
  refine ⟨cursorRoom,by decide +kernel,sent.space,sent.stack,sent.cursor,sent.arg,
    ⟨sent.present,sent.level,sent.flags,sent.kind,sent.address⟩,
    (h.more ok.positive).fields,?_,?_,?_⟩
  · rw [BitVec.ult_iff_toNat_lt,ok.limitNat]
    exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (fun eq => ok.positive (BitVec.eq_of_toNat_eq eq)))
  · rw [← ok.limit,BitVec.add_comm,BitVec.add_sub_cancel]
    exact ok.span.fit
  rw [ok.locked]
  decide +kernel

theorem Boundary.done (h : Boundary img b s a root word inv c k) (last : c.bytes = 0) :
    DescriptorMap.Drop.Ready b s root := by
  obtain ⟨z,iter⟩ := h.iterated
  refine ⟨iter.ready.room,by decide +kernel,?_,?_,h.anchor.view⟩
  · rw [iter.done last]; exact iter.ready.space
  rw [iter.done last]
  exact iter.ready.stack

theorem Chunk.Valid.pop (h : Chunk.Valid b c) (more : c.advance.bytes ≠ 0) :
    Forward.Advance.crosses (c.request child word).page (c.request child word).lock
      ((c.request child word).address (c.count-1)) := by
  have pos := h.progress.1
  have last : c.count-1 < (c.request child word).steps := Nat.sub_lt pos (by decide)
  refine ⟨by change Page.base.tag ≠ (Page.large .second).tag; decide +kernel,?_⟩
  rw [Forward.Inside.index,Install.Series.nextVA h.request last,Nat.sub_add_cancel pos,slotIndex]
  change Table.Enter.ord c.advance.start = _
  rw [(h.climb more).2]
  rfl

theorem afterPop {q : Install.Series.Request} (h : Install.Series.After b q v i)
    (cross : Forward.Advance.crosses q.page q.lock (q.address (i-1)))
    (leaf : q.page = .base) (stop : q.stop = descriptorEnd b) (locked : q.lock = livePage b) :
    DirectMap.Enter.CursorFields v.mem cursorDepth (q.address i) (descriptorEnd b)
        (.large .second) (livePage b) ∧ Descend.Gap v.mem .second := by
  have fields := h.fields
  rw [Install.Series.Request.levelAfter,Forward.Advance.nextLevel,ite_eq_left cross,leaf,stop,locked] at fields
  have active := h.active
  have ptr := h.ptr
  rw [ite_eq_left cross,leaf] at active
  rw [leaf] at ptr
  exact ⟨fields,active,_,ptr⟩

theorem Filed.returning (done : Filed b c u v child word) (ok : Chunk.Valid b c)
    (more : c.advance.bytes ≠ 0) : Returning b v c.advance := by
  obtain ⟨fields,gap⟩ := afterPop done.after (ok.pop more) rfl ok.limit ok.locked.symm
  exact ⟨fields,gap⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
