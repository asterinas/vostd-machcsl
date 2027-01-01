import M0.Runtime.Kspace.Table.Boot.Linear.SecondInput

/-! The base-page branch allocates a second child from the next live
cache slot. The frame comes from the pool left after the first child,
and the five remaining frames retain their original order. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {b : BootConfig} {s t u v z w : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def secondRows := (AllocEntry.decisionRows ++ code AllocEntry.allocate) ++ Cache.Request.rows

theorem secondIncluded : secondRows ⊆ cacheRows ++ attachRows := by
  intro row hit
  simp only [secondRows,cacheRows,allocateRows,requestRows,Cache.Request.rows,attachRows,
    storeRows,claimRows,List.mem_append] at hit ⊢
  rcases hit with (i|j)|(k|m)
  · exact .inl (.inl (.inl (.inr i)))
  · exact .inl (.inl (.inr j))
  · exact .inl (.inr k)
  exact .inr (.inl (.inl (.inl m)))

def secondPool (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  (result b r a).cache.pool.takeRange (newPage b r a) 4096

def afterFirst (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  (result b r a).cache.count - 4096

theorem Reached.secondFresh (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) :
    ∃ child xs, (result b r a).cache.pending.tail = child :: xs ∧ xs.length = 5 ∧
      Cached.Fresh b a (secondPool b r a) child ∧ apart (newPage b r a) 4096 child 4096 := by
  obtain ⟨first,ys,eq,len,_⟩ := entry.pending small
  cases ys with
  | nil => contradiction
  | cons child xs =>
    obtain ⟨_,mapped⟩ := entry.first
    obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := (mapped.install small).1.edits small
    have usable : Cached.Usable b a (result b r a).cache := closed.usable
    have sep := usable.disjoint
    rw [eq] at sep
    have gap := (List.pairwise_cons.mp sep).1 child List.mem_cons_self
    obtain ⟨diff,region,free⟩ := usable.fresh child (by rw [eq]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨child,xs,by rw [eq]; rfl,by simp only [List.length_cons] at len; omega,
      ⟨diff,region,?_⟩,?_⟩
    · rw [secondPool,newPage,eq]
      exact free.after_range gap
    rw [newPage,eq]
    exact gap

/-- Both the immediate and delayed descents consume the same cached frame. -/
def SecondTrace (img : Image) (b : BootConfig) (w v : State) (r : FreeRAM)
    (a : PAddr) : Prop :=
  ∃ child xs, (result b r a).cache.pending.tail = child :: xs ∧ xs.length = 5 ∧
    Cached.Fresh b a (secondPool b r a) child ∧ apart (newPage b r a) 4096 child 4096 ∧
    Served b (secondCall img w (newPage b r a)) v callDepth xs.reverse child (afterFirst b r a) 2

structure Second (img : Image) (b : BootConfig) (w v : State) (r : FreeRAM) (a word : PAddr) : Prop where
  before : Inventory img b (secondCall img w (newPage b r a)).mem r a word
    (BitVec.ofNat 16 (count b + 1))
  gp : v.regs.get 3 = KA.cpuLocal
  trace : SecondTrace img b w v r a

theorem SecondTrace.fields (h : SecondTrace img b w v r a) (gp : v.regs.get 3 = KA.cpuLocal) :
    v.regs.get 10 = 1 ∧ v.regs.get 3 = KA.cpuLocal ∧
      ∃ child xs, v.regs.get 11 = child ∧ (result b r a).cache.pending.tail = child :: xs ∧
        xs.length = 5 ∧ Cached.Fresh b a (secondPool b r a) child ∧
        Pages b v.mem xs.reverse (afterFirst b r a - 4096) ∧
        (afterFirst b r a - 4096).toNat + 4096 = (afterFirst b r a).toNat ∧
        AllocEntry.Claimed.Input b v child callDepth 2 := by
  obtain ⟨child,xs,eq,len,fresh,_,out⟩ := h
  exact ⟨out.post.tag,gp,child,xs,out.post.payload,eq,len,fresh,out.rest,out.debit,out.input⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

omit cov ram in
theorem cacheHit {xs : List PAddr} {old : PAddr} {d : Nat} {l : BitVec 8}
    (room : AllocEntry.Room d) (low : 48 ≤ d)
    (gp : s.regs.get 3 = KA.cpuLocal) (stack : s.regs.get 2 = Stack.addr d)
    (align : s.regs.get 11 = 4096) (size : s.regs.get 12 = 4096)
    (ra : s.regs.get 1 = AllocEntry.allocReturn) (level : s.regs.get 21 = l.setWidth 64)
    (space : Walk.StackSpace s.mem) (pages : Pages b s.mem (xs ++ [child]) old) :
    ∃ v : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Kspace.Next.allocator
      (s.own cpu) Cache.Request.rows AllocEntry.allocReturn (v.own cpu) ∧
      v.regs.get 3 = KA.cpuLocal ∧ Served b s v d xs child old l := by
  have slots : Cache.Request.Room d :=
    ⟨room.aligned,low,Nat.le_trans (Nat.le_add_right d _) room.upper⟩
  have req : Cache.Request.Ready s d (xs ++ [child]) old :=
    ⟨by rw [align]; decide,size,stack,gp,slots,space,pages.stock⟩
  obtain ⟨v,hit,out⟩ := Cache.Request.run cpu hc image (Tree.access cpu hc b rsw) req
  rw [ra,show jumpPc AllocEntry.allocReturn = AllocEntry.allocReturn by decide +kernel] at hit
  obtain ⟨rest,frame,cell⟩ := pages.pop p slots out
  exact ⟨v,hit,(out.kept 3 (by decide)).trans gp,out,
    ⟨(out.kept 2 (by decide)).trans stack,out.tag,out.payload,(out.kept 21 (by decide)).trans level,
      fun ok => out.shape.has (space ok),frame,rest.bounds,.ofCell cell,room⟩,rest,pages.debit.1⟩

omit cov ram in
theorem secondHit {xs : List PAddr} {old : PAddr}
    (gp : s.regs.get 3 = KA.cpuLocal) (stack : s.regs.get 2 = Stack.addr callDepth)
    (align : s.regs.get 11 = 4096) (size : s.regs.get 12 = 4096)
    (ra : s.regs.get 1 = AllocEntry.allocReturn) (level : s.regs.get 21 = 2)
    (space : Walk.StackSpace s.mem) (pages : Pages b s.mem (xs ++ [child]) old) :
    ∃ v : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Kspace.Next.allocator
      (s.own cpu) Cache.Request.rows AllocEntry.allocReturn (v.own cpu) ∧
      v.regs.get 3 = KA.cpuLocal ∧ Served b s v callDepth xs child old 2 :=
  cacheHit cpu hc image p callRoom cacheRoom.lower gp stack align size ra level space pages

theorem second (elf : Kspace.Next.ImageOK img) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (h : Attached img b s u t r a word)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third)
    (deep : Deeper b z w (newPage b r a)) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.entry
      iprop(w.own cpu ∗ expandedPages b real r a word) secondRows AllocEntry.allocReturn
      iprop(∃ v : State, ⌜Second img b w v r a word⌝ ∗ v.own cpu ∗ expandedPages b real r a word) := by
  have held := deep.inventory p ((h.inventory p cov entry small).afterResume p post)
  have ready := (h.afterResume p entry small post).1
  have test := deep.decidePath (rsw := rsw) cpu hc image p cov ram ready held.child
  let call := secondCall img w (newPage b r a)
  have before : Inventory img b call.mem r a word (BitVec.ofNat 16 (count b + 1)) :=
    held.stack p (callRoom.writes w) (by decide +kernel)
  obtain ⟨child,xs,eq,len,fresh,gap⟩ := entry.secondFresh small
  have pages := before.pages
  rw [eq,List.reverse_cons] at pages
  have space : Walk.StackSpace call.mem := fun ok => (callRoom.writes w).has (deep.space ok)
  have dispatch := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (AllocEntry.dispatchRun (s := secondTest w (newPage b r a)) before.constants elf)
  obtain ⟨v,path,gp,served⟩ := secondHit (rsw := rsw) (s := call) cpu hc image p
    deep.gp rfl rfl rfl rfl rfl space pages
  apply (((test.append dispatch).append path).frame (expandedPages b real r a word)).consequence .rfl
  iintro H
  iexists v
  iframe H
  ipureintro
  exact ⟨before,gp,child,xs,eq,len,fresh,gap,served⟩

end M0.Runtime.Kspace.Table.Boot.Linear
