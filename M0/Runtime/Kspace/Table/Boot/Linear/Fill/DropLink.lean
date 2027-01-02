import M0.Runtime.Kspace.Table.Boot.Linear.Fill.DropRun
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.DropView
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.DropTables
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.DropBounds

/-! Transfer the cursor guard to DFS release for every nonempty
suffix. All PTE pages remain framed. The lock bytes are still held
until the corresponding release calls. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

open Report (Word)
open PadIntegral (Read)
variable {u : State} {x : BitVec 32} {m n : Memory} {child : PAddr}

structure DroppedTail (b : BootConfig) (t u : State) (r : FreeRAM) (a word : PAddr) : Prop where
  args : Drop.Args u cursorDepth (a+4096) b.limit Drop.returnPC
  ready : Release.Enter.Ready b u (a+4096) cursorDepth (Cursor.Dfs.slice b.limit)
  region : Memset.Region b.ram (a+4096) 4096
  flag : Has u.mem (Unlock.flag b (a+4096)) 1
  parents : TailParents b u.mem a
  middle : Slot.Frame b (newPage b r a)
  midLevel : Word u.mem (Slot.pa b (newPage b r a) 0 + 3) 1 2
  midRegion : Memset.Region b.ram (newPage b r a) 4096
  midFlag : Has u.mem (Unlock.flag b (newPage b r a)) 1
  last : b.limit.toNat % 2^21 ≠ 0 → Slot.Frame b (nestedPage b r a)
  lastLevel : b.limit.toNat % 2^21 ≠ 0 → Word u.mem (Slot.pa b (nestedPage b r a) 0 + 3) 1 1
  lastRegion : b.limit.toNat % 2^21 ≠ 0 → Memset.Region b.ram (nestedPage b r a) 4096
  lastFlag : b.limit.toNat % 2^21 ≠ 0 → Has u.mem (Unlock.flag b (nestedPage b r a)) 1
  gp : u.regs.get 3 = KA.cpuLocal
  isa : PTE.Encode.ISA u.mem word b.harts
  bounds : Track.Published (Track.region b) u.mem
  rootSlot : RootSlot u.mem a
  keeps : ∀ k : BitVec 5, k ∉ [1,2,6,10,11,12,13,14,15] → u.regs.get k = t.regs.get k
  writes : Writes t.mem u.mem initStackPA initStackSize

theorem Final.dropped (h : Final img b s t r a x word) (p : Plan b) (cov : Descriptor.covered b)
    (rest : b.limit.toNat % 2^30 ≠ 0) (post : Destructor.Post t u (a+4096) b.limit) :
    DroppedTail b t u r a word := by
  obtain ⟨_,_,done⟩ := h.complete rest
  obtain ⟨_,prior,_⟩ := h.trace
  obtain ⟨_,_,entry,_⟩ := prior.partialPage rest
  have state := done.tables p cov entry
  have edit := post.writes
  have upper := state.upper.stack p edit
  have held := upper.parents.parentHeld
  have bottom := fun more => (state.bottom more).stack p edit
  obtain ⟨_,middle⟩ := upper.middle
  obtain ⟨_,_,locked⟩ := held.locked
  obtain ⟨_,_,mid⟩ := middle.locked
  obtain ⟨remaining,slot⟩ := done.resources p cov entry rest
  have bounds := remaining.pages.bounds
  exact ⟨post.toArgs,Release.Enter.fromDrop post.toArgs held cursorRoom (by decide +kernel) h.bounds,
    entry.live.region,Segment.narrow ⟨_,locked⟩ (by decide),upper.parents,
    middle.frame,middle.level,middle.region,Segment.narrow ⟨_,mid⟩ (by decide),
    fun ne => (bottom ne).frame,fun ne => (bottom ne).level,
    fun ne => (bottom ne).region,fun ne => (bottom ne).flag,
    (post.keeps 3 (by decide)).trans state.gp,state.isa.stack edit (by decide +kernel),
    ⟨edit.keep bounds.beginAt (.inl (by decide +kernel)),edit.keep bounds.endAt (.inl (by decide +kernel))⟩,
    post.rootSlot slot,post.keeps,edit⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
include hc image p cov

theorem dropTail (h : Final img b s t r a x word) (rest : b.limit.toNat % 2^30 ≠ 0) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Loop.finishedPC (t.own cpu)
      Drop.rows KA.unlockCursor (u.own cpu) ∧ DroppedTail b t u r a word := by
  obtain ⟨_,_,done⟩ := h.complete rest
  obtain ⟨u,path,post⟩ := Destructor.run cpu hc image (Tree.access cpu hc b rsw) done.ready
  exact ⟨u,path,h.dropped p cov rest post⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
