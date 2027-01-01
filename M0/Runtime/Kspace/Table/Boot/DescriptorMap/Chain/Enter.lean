import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Spec

/-! From a live allocator and live root guard, the next cursor call
reaches the vacancy check with the original caller's stack preserved. -/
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

theorem guardSlot (small : Cursor.wide b.limit = false) (locked : livePage b = .large .second) :
    (guard b).index = 1 := by
  have eq := liveTag small
  rw [locked] at eq
  generalize guard b = g at *
  rcases g.cases with rfl|rfl|rfl|rfl <;> first | rfl | contradiction

theorem Inside.range (post : Inside s t b c) (h : CursorRange b s.mem) : CursorRange b t.mem := by
  have read {addr k x} (old : Read imageBank s.mem addr k x)
      (lo : (physical entrySP).toNat + 160 ≤ (physical addr).toNat) :
      Read imageBank t.mem addr k x := ⟨old.1,post.writes.keep old.2 (.inl lo)⟩
  exact ⟨read h.token (by decide +kernel),read h.location (by decide +kernel),
    read h.position (by decide +kernel),post.fields.stop⟩

theorem Inside.source (post : Inside s t b c) (h : Boundary img b s a root word inv c k)
    (p : Plan b) (small : Cursor.wide b.limit = false) (ok : Chunk.Valid b c)
    (credit : 1 ≤ inv.pending.length) :
    Descend.Source img b s (Walk.initial t) root a root word (guard b) inv .second (c.aim k) 0 := by
  have rank : (guard b).level.setWidth 8 = 2 := by rw [← liveLevel small,ok.locked]; rfl
  have slot := guardSlot small ok.locked
  have old := h.anchor.original
  have supply : Supply img b s.mem a root word (guard b) inv 1 (BitVec.ofNat 16 k) :=
    ⟨by rw [← liveLevel small]; exact old.held,h.count,old.mapped,h.stock,h.usable,h.away,credit,h.waiting⟩
  have nextSupply := supply.stack p post.writes (by decide +kernel)
  have nextView := h.anchor.view.transfer cursorRoom post.writes (by rw [slot]; decide +kernel)
  have empty := (h.more ok.positive).gap.empty
  obtain ⟨_,ptr⟩ := (h.more ok.positive).gap.stale
  have gap : Descend.Gap t.mem .second :=
    ⟨⟨empty.1,post.writes.keep empty.2 (.inl (by decide +kernel))⟩,
      _,ptr.1,post.writes.keep ptr.2 (.inl (by decide +kernel))⟩
  refine ⟨⟨⟨(post.keeps 3 (by decide)).trans h.gp,
      ⟨post.cursor,post.tag,post.factor,post.bias⟩,post.arg,rfl,rfl⟩,
    ⟨post.saved,post.request,post.fields.current,post.fields.start,post.range h.range⟩,
    post.fields.level,gap,by intro eq; contradiction,⟨⟨?_,old.mapped⟩,nextView⟩,?_⟩,
    nextSupply,rank,h.away⟩
  · exact old.held.keep p post.writes (by decide +kernel)
  rw [slot]
  decide +kernel

theorem Inside.vacant (post : Inside s t b c) (h : Boundary img b s a root word inv c k)
    (p : Plan b) (small : Cursor.wide b.limit = false) (ok : Chunk.Valid b c)
    (credit : 1 ≤ inv.pending.length) :
    Walk.Vacant b (Walk.initial t) root .second c.va := by
  have source := post.source h p small ok credit
  have view := source.pending.anchor.view
  have slot := guardSlot small ok.locked
  have active := view.active
  have ptr := view.descriptor
  rw [slot] at active ptr
  have guardAt : Check.Guard t.mem root cursorDepth (.large .second) c.va :=
    ⟨active,ptr,post.fields.start⟩
  have frame := source.supply.held.frame
  have lvl := source.supply.held.level
  rw [source.level] at lvl
  exact ⟨⟨post.cursor,post.current,by change t.regs.get 21 ≤ _; rw [post.tag]; decide +kernel,
    post.bias,rfl,guardAt,frame.aligned,slotIndex _ _,slotBound _ _⟩,post.stack,frame,lvl,
    source.supply.mapped,post.space⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
