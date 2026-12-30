import M0.Runtime.Kspace.Table.Boot.Linear.Request

/-! The lower table uses the same vtable as the root. Recover its
read-only words from the completed constructor and transport them
through the mapping loop, including the indirect entry's spills. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {b : BootConfig} {s t u : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

theorem Reached.constants (h : Reached img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    ReadOnly img s.mem := by
  obtain ⟨_,⟨⟨_,first⟩,_⟩,_⟩ := h.trace
  obtain ⟨seen,_⟩ := first.install small
  obtain ⟨start,⟨_,_,_,closed,_⟩,edits⟩ := seen.edits small
  have stable : PreservesData start.mem s.mem := edits.data p (seen.firstFrame p cov small)
  intro q k hit
  obtain ⟨lo,hi⟩ : initRoPA.toNat ≤ q.toNat ∧ q.toNat+k ≤ initRoPA.toNat + initRoSize :=
    View.inside_iff.mpr hit
  refine stable (closed.ready.ro hit) (Nat.le_trans (by decide +kernel) lo)
    (Nat.le_trans hi (by decide +kernel)) ?_
  have gap : apart preemptPA 4 initRoPA initRoSize := by decide +kernel
  rcases gap with low|high
  · exact Or.inl (Nat.le_trans low lo)
  exact Or.inr (Nat.le_trans hi high)

def allocateRows := requestRows ++ code AllocEntry.allocate

structure Allocating (img : Image) (b : BootConfig) (s u t : State) (a word : PAddr) : Prop where
  live : Live s.mem b t.mem a word (count b)
  constants : ReadOnly img t.mem
  trace : ∃ v, Requested s.mem b u v a word ∧ t = AllocEntry.forwarded img v

theorem Allocating.args (h : Allocating img b s u t a word) :
    t.regs.get 2 = Stack.addr callDepth ∧ t.regs.get 1 = AllocEntry.allocReturn ∧
    t.regs.get 10 = Feed.dataPtr img ∧ t.regs.get 11 = 4096 ∧ t.regs.get 12 = 4096 ∧
    t.regs.get 8 = entrySP ∧ t.regs.get 20 = parentRef b ∧ t.regs.get 21 = 3 ∧
    t.regs.get 19 = Stack.addr cursorDepth + 327 ∧ t.regs.get 18 = Cursor.location ∧
    Walk.StackSpace t.mem := by
  obtain ⟨_,req,rfl⟩ := h.trace
  obtain ⟨sp,arg,parent,level,_,token,loc,_,space⟩ := req.fields
  exact ⟨sp,rfl,rfl,rfl,rfl,arg,parent,level,token,loc,space⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc bank p cov ram

theorem allocate (elf : Next.ImageOK img)
    (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.Enter.anotherPC
      iprop(t.own cpu ∗ pages b real r a word) allocateRows Next.allocator
      iprop(z.own cpu ∗ pages b real r a word) ∧ Allocating img b s t z a word := by
  obtain ⟨v,path,req⟩ := request (rsw := rsw) (real := real) cpu hc bank p cov ram h small rest
  have ro : ReadOnly img v.mem := req.live.constants (h.constants p cov small)
  have invoke := Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (AllocEntry.dispatchRun (s := v) ro elf)
  exact ⟨_,path.append (invoke.frame _),req.live,ro,v,req,rfl⟩

end M0.Runtime.Kspace.Table.Boot.Linear
