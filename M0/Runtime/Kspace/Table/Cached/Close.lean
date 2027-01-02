import M0.Runtime.Kspace.Table.Cached.Spend

/-! Success at slot 511 releases the parent lock and restores preemption.
The remaining cached pages stay usable. The restored counter, descriptor
contents and free-list accounting are properties of the return state. -/
namespace M0.Runtime.Kspace.Table.Cached
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Pool.Transfer.Pools (View)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {r : FreeRAM} {root a old : PAddr} {y : View}
    {history : Refill.History} {used : List PAddr} {inv : Inventory}
    {img : Image} {real : BootImage} {d : Nat} {s t : State} {m m' : Memory}
    {x : BitVec 32} {l : BitVec 8} {n : BitVec 16} {regs : RegMap}

structure Usable (b : BootConfig) (root : PAddr) (inv : Inventory) : Prop where
  fresh : ∀ z ∈ inv.pending, Fresh b root inv.pool z
  disjoint : Disjoint inv.pending

theorem Usable.spend (h : Usable b root inv) (k : Nat) : Usable b root (spend inv k) := by
  induction k generalizing inv with
  | zero => exact h
  | succ k ih =>
    rcases inv with ⟨r,_ | ⟨a,xs⟩,used,old⟩
    · exact h
    rw [Cached.spend]
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h.disjoint
    refine ih ⟨?_,tail⟩
    intro z hz
    obtain ⟨diff,region,free⟩ := h.fresh z (List.mem_cons_of_mem _ hz)
    exact ⟨diff,region,free.after_range (head z hz)⟩

theorem Refilled.usable (h : Refilled b root r a old y) (used : List PAddr) :
    Usable b root (received r a old used) :=
  ⟨h.remaining,separated h.frame⟩

structure Closed (img : Image) (b : BootConfig) (regs : RegMap) (t : State)
    (root : PAddr) (x : BitVec 32) (l : BitVec 8) (n : BitVec 16)
    (inv : Inventory) (y : View) (history : Refill.History) : Prop where
  trace : ∃ s, Leave.Post b regs s t root x
  guard : Word t.mem preemptPA 4 x
  count : Word t.mem (Slot.pa b root 0) 2 n
  level : Word t.mem (Slot.pa b root 0 + 3) 1 l
  ready : Ready img b inv t.mem
  reserve : Reserve b t.mem root y history
  away : ∀ z ∈ inv.pending, Reserve.Away y z
  usable : Usable b root inv
  funded : Funded inv y
  free : Available b inv.pool y
  gp : t.regs.get 3 = KA.cpuLocal
  space : Walk.StackSpace t.mem
  frame : Slot.Frame b root
  mapped : Memset.Region b.ram root 4096
  archive : Archive b root y inv.used inv.pending t.mem
  refs : Word t.mem (Slot.pa b root 5) 8 1

theorem Ready.preempt (h : Ready img b inv m) (p : Plan b) (w : Writes m m' preemptPA 4) :
    Ready img b inv m' :=
  ⟨h.pages.lower p w (by decide +kernel) (by decide +kernel),
    (fun {_ _} ok => Boot.constantsAfter h.ro w (by decide +kernel) ok),
    h.cell.imp fun _ cell => cell.move fun c old => w.keep old c.counter⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem close (p : Plan b)
    (out : Loop.Ended (supply (GF := GF) y img b root real history) b regs root d x l n inv t)
    (usable : Usable b root inv) (funded : Funded inv y) (free : Available b inv.pool y) :
    Closed img b regs t root x l n inv y history := by
  obtain ⟨_,_,counter,count,level⟩ := out.fields p
  obtain ⟨s,⟨iter,live,reserve,archive,away⟩,done⟩ := out
  obtain ⟨m,unlock,enabled⟩ := done.writes
  have addr : Leave.counter s = preemptPA := by
    rw [Leave.counter,Borrow.Guard.counter,iter.gp]
    kernel_rfl
  rw [addr] at enabled
  have absent : root ∉ inv.pending := fun mem => (usable.fresh root mem).1 rfl
  have saved : Acquired img b inv root s.mem := ⟨live,iter.slot,absent⟩
  have savedNodes := (archive.unlock p iter.slot unlock (.inl rfl)).below p enabled
    (by decide +kernel)
  have refs := unlock.keep iter.refs (.inl (by
    rw [Unlock.flag_nat iter.slot p,Claim.position p iter.slot 5]
    omega))
  exact ⟨⟨s,done⟩,counter,count,level,(saved.release p unlock).preempt p enabled,
    (reserve.release p iter.slot reserve.separate unlock).preempt p enabled,
    away,usable,funded,free,(done.keeps 3 (by decide)).trans iter.gp,
    fun hit => enabled.has (unlock.has (iter.live.space hit)),iter.slot,iter.region,savedNodes,
    enabled.keep refs (.inl (Nat.le_trans (by decide +kernel) (iter.slot.afterData p)))⟩

end M0.Runtime.Kspace.Table.Cached
