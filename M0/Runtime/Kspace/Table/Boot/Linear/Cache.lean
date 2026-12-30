import M0.Runtime.Kspace.Table.Boot.Linear.Allocate
import M0.Runtime.Kspace.Cache.Request.Layout

/-! Execute the allocator prologue with the current stack and return
address. The cache address is computed from the live CPU-local base.
The first cache load is outside this contract. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3400000

variable {b : BootConfig} {s t u : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def cacheRows := allocateRows ++ Next.Request.rows

theorem cacheRoom : Cache.Request.Room callDepth := by constructor <;> decide +kernel

structure AtCache (img : Image) (b : BootConfig) (s u t : State) (a word : PAddr) : Prop where
  live : Live s.mem b t.mem a word (count b)
  constants : ReadOnly img t.mem
  trace : ∃ v, Allocating img b s u v a word ∧ Next.Request.Post v t

theorem AtCache.fields (h : AtCache img b s u t a word) :
    t.regs.get 2 = Stack.addr (callDepth-48) ∧ t.regs.get 1 = AllocEntry.allocReturn ∧
    t.regs.get 8 = 4096 ∧ t.regs.get 9 = 0 ∧ t.regs.get 18 = Next.cache t.regs ∧
    Walk.StackSpace t.mem := by
  obtain ⟨v,call,post⟩ := h.trace
  obtain ⟨stack,ra,_,_,_,_,_,_,_,_,space⟩ := call.args
  refine ⟨post.sp.trans (cacheRoom.position stack),(post.keeps 1 (by decide)).trans ra,
    post.size,post.sie,?_,?_⟩
  · rw [post.address,Next.cache,Next.cache,post.keeps 3 (by decide)]
  rw [post.mem]
  exact fun hit => (cacheRoom.footprint stack).has (space hit)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc bank p cov ram

theorem toCache (elf : Next.ImageOK img)
    (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.Enter.anotherPC
      iprop(t.own cpu ∗ pages b real r a word) cacheRows Next.exitPC
      iprop(z.own cpu ∗ pages b real r a word) ∧ AtCache img b s t z a word := by
  obtain ⟨v,path,call⟩ := allocate (rsw := rsw) (real := real) cpu hc bank p cov ram elf h small rest
  obtain ⟨stack,_,_,align,size,_,_,_,_,_,space⟩ := call.args
  obtain ⟨z,first,post⟩ := Next.Request.run (s := v) cpu hc bank (Tree.access cpu hc b rsw)
    (by rw [align]; decide) size (cacheRoom.writable stack space)
  have edit : Writes v.mem z.mem (Cache.Request.first callDepth) 40 := by
    rw [post.mem]
    exact cacheRoom.footprint stack
  exact ⟨_,path.append (first.frame _),call.live.belowCursor p edit (by decide +kernel),
    Next.keepReadOnly edit call.constants cacheRoom.below,v,call,post⟩

end M0.Runtime.Kspace.Table.Boot.Linear
