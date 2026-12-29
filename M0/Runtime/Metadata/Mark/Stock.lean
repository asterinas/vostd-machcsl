import M0.Runtime.Metadata.Mark.Separate
import M0.Runtime.Metadata.Mark.Construct

/-! The state of the descriptor array between successful segment
constructions. In addition to retaining older vtables, every frame
not yet claimed remains available for a later constructor. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL M0.Early M0.Mapped Allocation Borrow M0.Regions.Normalize Pools
open Scan (model)
open FrameMeta (metaSP)
open Cursors (afterMetadata)

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

structure Stock (b : BootConfig) (c : Cursors) (done : List Kind) (m : Memory) : Prop where
  table : Table (layoutFor b).regions m
  jump : Jump m
  published : Track.Published (Track.region b) m
  bounds : Track.Bounds (Track.region b) m
  space : Walk.StackSpace m
  saved : Caller.Held m
  earlier : ∀ i ∈ (model b c).pieces, Construct.Occupied b ((model b c).piece i) m
  claimed : ∀ k ∈ done, Construct.OccupiedAt b (interval b k) m k.segment.vtable
  cell : ∀ a, Slot.Frame b a → Inventory.Outside (model b c) (model b c).pieces a →
    (∀ k ∈ done, ¬ (interval b k).contains a) → Slot.Cell b m a

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {k : Kind}
    {done : List Kind} {n : Nat} {m : Memory} {s t : State}

theorem Stock.initial (post : Inventory.Post b c s t) :
    Stock b c [] t.mem :=
  ⟨post.source.table,post.source.jump,post.inputs.published,post.inputs.bounds,post.space,
    post.source.saved,post.occupied,by simp,fun a f away _ => post.cell a f away⟩

theorem Stock.fresh (h : Stock b c done m) (p : Plan b) (supply : Captured.Supply b c r)
    (pages : Cursors.Progress (afterMetadata b) c n) (new : k ∉ done) :
    Construct.Fresh b (interval b k) m := by
  intro a hit f
  apply h.cell a f (outside p supply hit)
  intro j member
  exact disjoint p supply pages (fun eq : k = j => new (eq.symm ▸ member)) hit

theorem Stock.ready {ra : PAddr} (h : Stock b c done s.mem) (p : Plan b)
    (supply : Captured.Supply b c r) (pages : Cursors.Progress (afterMetadata b) c n)
    (new : k ∉ done) (active : enabled b k)
    (sp : s.regs.get 2 = metaSP) (dest : s.regs.get 10 = metaSP+88)
    (lo : s.regs.get 11 = (interval b k).lo) (hi : s.regs.get 12 = (interval b k).hi)
    (ret : s.regs.get 1 = ra) (even : jumpPc ra = ra := by decide +kernel) :
    Construct.ReadyAt (metaSP+88) ra b (interval b k) s :=
  ⟨⟨sp,dest,lo,hi,h.space,h.published,Mark.bounds p k,(span p active).nonempty⟩,
    .inr rfl,even,ret,h.fresh p supply pages new⟩

theorem Stock.step (h : Stock b c done s.mem) (p : Plan b)
    (supply : Captured.Supply b c r) (pages : Cursors.Progress (afterMetadata b) c n)
    (new : k ∉ done) (post : Construct.PostAt k.segment (metaSP+88) b (interval b k) s t) :
    Stock b c (k :: done) t.mem := by
  obtain ⟨table,jump,saved⟩ := references p post h.table h.jump h.saved
  refine ⟨table,jump,
    ⟨post.keep p h.published.beginAt,post.keep p h.published.endAt⟩,
    ⟨⟨h.bounds.first.1,post.keep p h.bounds.first.2⟩,⟨h.bounds.last.1,post.keep p h.bounds.last.2⟩⟩,
    post.space,saved,?_,?_,?_⟩
  · intro i mem a hit frame
    apply post.retain p frame _ (h.earlier i mem a hit frame)
    exact fun claimed => outside p supply claimed i mem hit
  · intro j mem a hit frame
    rcases List.mem_cons.mp mem with eq | older
    · subst j
      exact post.occupied p a hit frame
    exact post.retain p frame
      (disjoint p supply pages (fun eq : j = k => new (eq ▸ older)) hit)
      (h.claimed j older a hit frame)
  intro a frame off later
  exact post.cell p frame (later k (.head _)) (h.cell a frame off (fun _ mem => later _ (.tail _ mem)))

end M0.Runtime.Metadata.Mark
