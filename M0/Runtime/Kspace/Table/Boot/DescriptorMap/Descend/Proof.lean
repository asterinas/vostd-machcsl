import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend.Guard

/-! Each invocation consumes exactly one cached page. It preserves
the parent table and returns a zeroed, locked child, with all other
page ownership passed back to the caller. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DirectMap
open Cursor.New
open Cursor.Dfs.Start (Depth)
open Report (Word)
open PadIntegral (Read)
open DirectMap.Resume (Step)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child parent root : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i d : Nat}
    {g : Pack.Guard} {inv : Cached.Inventory} {l : Depth} {step : Step}
    {m n : Memory} {job : Aim} {extra : Nat}

theorem Finished.input (h : Finished img b t u root a child word inv step job extra)
    (same : job.page = target step) (encodes : Borrow.Encode.guardMask &&& job.pa = 0) :
    Install.Leaf.Ready b u (Attach.fresh inv) job.page job.va job.pa word (slot job.page job.va) 0 := by
  have current := h.guard
  have level := h.level
  have rank := h.supply.held.level
  have tag : (nextGuard step).level.setWidth 8 = (target step).level := by cases step <;> rfl
  rw [tag] at rank
  rw [← same] at current level rank
  exact ⟨h.regs.test,h.stack,h.regs.arg,current,level,h.supply.held.frame,h.supply.mapped,
    slotIndex _ _,slotBound _ _,h.space,h.stable.request,rank,h.supply.count,
    h.supply.stock.isa,encodes⟩

theorem Finished.destination (h : Finished img b t u (node b r a parent) a child word inv step)
    (p : Plan b) (small : Cursor.wide b.limit = false)
    (region : Backed b) (same : width b = target step)
    (pageEq : destination b r a parent = Attach.fresh inv)
    (paid : balance b r a = Attach.spent inv)
    (mid : double b = true → child = Attach.fresh (inventory b r a) ∧ (depth step).level = 2)
    (count : double b = false → Word u.mem (Slot.pa b (node b r a parent) 0) 2 1) :
    Destination img b t u r a word parent := by
  have tag : (nextGuard step).level.setWidth 8 = (target step).level := by cases step <;> rfl
  refine ⟨?_,h.stable.saved,h.stable.current,h.stable.range,h.regs.gp,?_,?_,?_,?_,?_,h.anchor,?_,?_,?_,fun _ => count⟩
  · rw [pageEq]; exact h.input same (encodable p small region)
  · rw [pageEq,same,← tag]; exact h.supply.held
  · rw [paid]; exact h.supply.stock
  · rw [paid]; exact h.supply.usable
  · rw [paid,pageEq]; exact h.supply.away
  · rw [paid]
    exact Nat.le_trans (by cases step <;> decide) h.supply.enough
  · intro two
    obtain ⟨addr,level⟩ := mid two
    rw [← addr,← level]
    exact h.parentHeader
  · rw [pageEq,paid]; exact h.supply.waiting
  rw [paid]
  exact h.away

structure Change (b : BootConfig) (v u : State) (child : PAddr) (inv : Cached.Inventory)
    (entries : BitVec 16) : Prop where
  count : Word u.mem (Slot.pa b child 0) 2 (entries+1)
  locks : Allocate.KeepsLocks b v.mem u.mem (Attach.fresh inv)

theorem changeAfter (h : Call img b t v root a child word inv step job extra) (p : Plan b)
    (out : Attach.Attached img b v z a child word (depth step) inv job.count)
    (post : Resume.Post z u origin (Slot.va (Attach.fresh inv) 0) step) :
    Change b v u child inv job.count := by
  obtain ⟨_,level,pair⟩ := post.writes
  have hi : (physical (origin + step.offset)).toNat + 16 ≤ initStackPA.toNat + initStackSize :=
    by cases step <;> decide +kernel
  constructor
  · have above := Nat.le_trans Cursor.Dfs.Root.stackBelow (h.ready.held.frame.afterDataAt p 0 (by decide))
    exact pair.keep (level.keep out.count (.inl (Nat.le_trans (by decide +kernel) above)))
      (.inl (Nat.le_trans hi above))
  intro addr rank neq old
  exact ((out.locks neq old).keep p level (by decide +kernel)).keep p pair hi

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem publish (elf : Kspace.Next.ImageOK img) (h : Call img b t v root a child word inv step job extra)
    (f : Bytes := fun _ => 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocatePC
      iprop((Attach.tested v child (depth step)).own cpu ∗ block child 4096 f ∗
        real.pool inv.pool.free)
      onceRows (Resume.exitPC step job.page.tag)
      iprop(∃ u : State, ⌜Finished img b t u root a child word inv step job extra ∧
          Change b v u child inv job.count⌝ ∗ u.own cpu ∗
        block child 4096 (Attach.page inv (job.index step) f) ∗
        block (Attach.fresh inv) 4096 (fun _ => 0) ∗ real.pool (Attach.spent inv).pool.free) := by
  have start := Attach.run (rsw := rsw) (real := real) cpu hc image p cov ram elf h.ready f
  unfold onceRows
  apply start.bind (own := fun z : State => iprop(z.own cpu ∗
    block child 4096 (Attach.page inv (job.index step) f) ∗
    block (Attach.fresh inv) 4096 (fun _ => 0) ∗ real.pool (Attach.spent inv).pool.free))
  intro z out
  obtain ⟨u,path,post⟩ := Resume.run cpu hc image (Tree.access cpu hc b rsw)
    (h.resume out) (layout step)
  apply (path.frame _).consequence .rfl
  iintro H
  iexists u
  iframe H
  ipureintro
  exact ⟨h.finished p out post,changeAfter h p out post⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
