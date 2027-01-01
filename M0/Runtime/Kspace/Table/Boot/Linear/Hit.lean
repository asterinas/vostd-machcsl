import M0.Runtime.Kspace.Cache.Request.Link
import M0.Runtime.Kspace.Table.Boot.Linear.Cache

/-! The partial final chunk requests a lower-level page via an indirect
entry. Its argument and parent pointers differ from the root builder's
stack layout. The allocator still returns to the same instruction. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {img : Image} {b : BootConfig} {s u t z : State} {a word old child : PAddr}
    {xs : List PAddr} {r : FreeRAM} {x : BitVec 32}

theorem pendingLength (b : BootConfig) (r : FreeRAM) (a : PAddr) :
    (result b r a).cache.pending.length = 7 := by
  have sum := (Replenish.Cycle.totals (i := 263) (by decide) (linked a)
    (inventory b r a) (Refill.view b) (Refill.History.first b)).1
  change (result b r a).cache.pending.length + 249 = 256 at sum
  omega

/-- Use the root constructor's actual remaining inventory. Its nonempty
prefix is independent of the CPU count, RAM size and the last block address. -/
theorem Reached.pending (h : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) :
    ∃ child xs, (result b r a).cache.pending = child :: xs ∧ xs.length = 6 ∧
      Cached.Fresh b a (result b r a).cache.pool child := by
  obtain ⟨_,first⟩ := h.first
  obtain ⟨seen,_⟩ := first.install small
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := seen.edits small
  have sum := pendingLength b r a
  cases eq : (result b r a).cache.pending with
  | nil => rw [eq,List.length_nil] at sum; omega
  | cons child xs =>
    rw [eq,List.length_cons] at sum
    exact ⟨child,xs,rfl,by omega,closed.usable.fresh child (by rw [eq]; exact .head _)⟩

theorem Allocating.localPages (h : Allocating img b s u t a word) (p : Plan b)
    (gp : u.regs.get 3 = KA.cpuLocal) (stock : Pages b u.mem xs old) :
    t.regs.get 3 = KA.cpuLocal ∧ Pages b t.mem xs old := by
  obtain ⟨_,req,rfl⟩ := h.trace
  obtain ⟨_,v,down,entry,_,rfl⟩ := req.trace
  have saved := (entry.keeps 3 (by decide)).trans ((down.keeps 3 (by decide)).trans gp)
  rw [← down.mem] at stock
  have copy := stock.stack p entry.writes (by decide +kernel)
  exact ⟨saved,copy.stack p (callRoom.writes v) (by decide +kernel)⟩

structure AtReturn (img : Image) (b : BootConfig) (s u z : State) (r : FreeRAM)
    (a word : PAddr) : Prop where
  gp : z.regs.get 3 = KA.cpuLocal
  trace : ∃ t, AtCache img b s u t a word ∧ ∃ v child xs,
    Allocating img b s u v a word ∧ Next.Request.Post v t ∧
    (result b r a).cache.pending = child :: xs ∧ xs.length = 6 ∧
    Cached.Fresh b a (result b r a).cache.pool child ∧
    Served b v z callDepth xs.reverse child (result b r a).cache.count 3

theorem AtReturn.constants (h : AtReturn img b s u z r a word) : ReadOnly img z.mem := by
  obtain ⟨_,_,_,_,_,call,_,_,_,_,out⟩ := h.trace
  exact out.ro cacheRoom.lower call.constants

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K) (p : Plan b)
include hc bank access p

theorem AtCache.serve (h : AtCache img b s u t a word)
    (gp : u.regs.get 3 = KA.cpuLocal) (stock : Pages b u.mem (xs ++ [child]) old) :
    ∃ z, Binary.path phys K cpu cfg Next.exitPC (t.own cpu) Cache.Hit.rows
      AllocEntry.allocReturn (z.own cpu) ∧ z.regs.get 3 = KA.cpuLocal ∧ ∃ v, Allocating img b s u v a word ∧
        Next.Request.Post v t ∧ Served b v z callDepth xs child old 3 := by
  obtain ⟨v,call,prologue⟩ := h.trace
  obtain ⟨localBase,live⟩ := call.localPages p gp stock
  obtain ⟨sp,ret,_,align,size,_,_,level,_,_,space⟩ := call.args
  have ready : Cache.Request.Ready v callDepth (xs ++ [child]) old :=
    ⟨by rw [align]; decide,size,sp,localBase,cacheRoom,space,live.stock⟩
  obtain ⟨z,path,out⟩ := Cache.Request.resume cpu hc bank access ready prologue
  rw [ret,show jumpPc AllocEntry.allocReturn = AllocEntry.allocReturn by decide +kernel] at path
  obtain ⟨rest,frame,cell⟩ := live.pop p cacheRoom out
  exact ⟨z,path,(out.kept 3 (by decide)).trans localBase,v,call,prologue,out,⟨(out.kept 2 (by decide)).trans sp,out.tag,out.payload,
    (out.kept 21 (by decide)).trans level,fun hit => out.shape.has (space hit),
    frame,rest.bounds,.ofCell cell,callRoom⟩,rest,live.debit.1⟩

variable (cov : Descriptor.covered b)
include cov

theorem toHit (h : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (atCache : AtCache img b s u t a word) :
    ∃ z, Binary.path phys K cpu cfg Next.exitPC (t.own cpu) Cache.Hit.rows
      AllocEntry.allocReturn (z.own cpu) ∧ AtReturn img b s u z r a word := by
  obtain ⟨child,xs,eq,len,fresh⟩ := h.pending small
  have pages := h.localPages p cov small
  rw [eq,List.reverse_cons] at pages
  obtain ⟨z,path,localBase,v,call,prologue,out⟩ := atCache.serve cpu hc bank access p h.gp pages
  exact ⟨z,path,localBase,t,atCache,
    v,child,xs,call,prologue,eq,len,fresh,out⟩

end M0.Runtime.Kspace.Table.Boot.Linear
