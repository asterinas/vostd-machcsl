import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.Kspace.Next.Code
import M0.Runtime.FrameAllocator.WriteLog.Spec
import M0.Runtime.FrameAllocator.Feed.Globals
import M0.Runtime.FrameAllocator.Stack
import M0.Runtime.Init.CpuLocal.Address
import M0.Runtime.Metadata.StackStores

namespace M0.Runtime.FrameAllocator
open MachCSL M0.Early Allocation Metadata.Borrow

theorem Framed.has {m : Memory} (stack : Framed m) {a : PAddr} {n : Nat}
    (hit : (stackArea (fun _ => 0)).covers a n = true) : Has m a n := by
  obtain ⟨head,xs,tail,rfl,hi⟩ := stack
  exact ⟨(stackArea xs).read a n,(stackWord hi).mpr ((head_word (s := stackArea xs) hit).mpr rfl)⟩

theorem Framed.space {m : Memory} (stack : Framed m) : Walk.StackSpace m :=
  fun hit => stack.has hit

end M0.Runtime.FrameAllocator

/-! The allocation callback receives a one-page request. It reaches
the cache address in s2 without inspecting the cache. Both new frames
retain their saved registers, including the two distinct return PCs. -/
namespace M0.Runtime.Kspace.Next
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Format (Literal)

set_option maxRecDepth 65536

def sp := WriteLog.Place.caller .kspace
def tableSP := sp + (-112)
def allocSP := tableSP + (-48)
def cacheSlot := KA.frameCache
def cache (r : RegMap) := CpuLocal.address (r.get 3) KA.cpuLocal cacheSlot

abbrev ImageOK (img : Image) := Feed.MethodAt img 0x18 allocator

theorem ImageOK.ofFeed {img : Image} (h : Feed.ImageOK img)
    (method : Literal img (Feed.tablePtr img + 0x18) 8 allocator)
    (legal : Early.legal (Feed.tablePtr img + 0x18) 8 imageBank = true) : ImageOK img :=
  ⟨h.object,h.vtable,method,legal⟩

structure Ready (s : State) (img : Image) : Prop where
  sp : s.regs.get 2 = Next.sp
  space : Walk.StackSpace s.mem
  ro : ReadOnly img s.mem
  data : ImageOK img

def tableSave : Saves := [(1,104),(8,96),(9,88),(18,80),(19,72),(20,64),(21,56),(22,48),(23,40)]
def allocSave : Saves := [(1,40),(8,32),(9,24),(18,16),(19,8)]

def tableRegs (r : RegMap) := (r.set 1 (rv_next% entry [2])).set 2 tableSP
def allocReturn := rv_next% newTable [18]
def called (data table : PAddr) (r : RegMap) :=
  let q := ((tableRegs r).set 10 (PcRel.upper dispatchPC KA.frameAllocatorRef)).set 10 KA.frameAllocatorRef
  let q := ((q.set 11 table).set 10 data).set 13 allocator
  ((q.set 11 4096).set 12 4096).set 1 allocReturn

def allocRegs (data table : PAddr) (r : RegMap) := (called data table r).set 2 allocSP

/-- The allocator saves the return PC and callee-saved registers.
Neither word of the trait object appears in the saved frame. -/
def spills (r : RegMap) :=
  assignments (tableRegs r) tableSave ++ assignments ((r.set 1 allocReturn).set 2 allocSP) allocSave

theorem spills_eq (data table : PAddr) (r : RegMap) :
    spills r = assignments (tableRegs r) tableSave ++ assignments (allocRegs data table r) allocSave := by
  apply congrArg (assignments (tableRegs r) tableSave ++ ·)
  simp +decide [assignments,allocSave,allocRegs,called,tableRegs,RegMap.get,RegMap.set]

structure Post (s t : State) : Prop where
  ra : t.regs.get 1 = allocReturn
  sp : t.regs.get 2 = allocSP
  size : t.regs.get 8 = 4096
  sie : t.regs.get 9 = 0
  address : t.regs.get 18 = cache s.regs
  keeps : ∀ k : BitVec 5, k ∉ [1,2,8,9,10,11,12,13,18] → t.regs.get k = s.regs.get k
  saved : ∀ x ∈ spills s.regs, Report.Word t.mem (physical x.1) 8 x.2
  writes : Writes s.mem t.mem (physical allocSP) 160

variable {s t : State} {img : Image}

theorem Ready.ofFramed (ptr : s.regs.get 2 = Next.sp) (stack : Framed s.mem)
    (ro : ReadOnly img s.mem) (data : ImageOK img) : Ready s img :=
  ⟨ptr,stack.space,ro,data⟩

theorem Post.framed (h : Post s t) (g : Framed s.mem) : Framed t.mem :=
  g.keep h.writes.toShape

theorem Post.space (h : Post s t) (g : Walk.StackSpace s.mem) : Walk.StackSpace t.mem :=
  fun hit => h.writes.has (g hit)

theorem keepReadOnly {m u : Memory} {p : PAddr} {n : Nat}
    (wrote : Writes m u p n) (g : ReadOnly img m)
    (below : p.toNat+n ≤ initRoPA.toNat := by decide +kernel) : ReadOnly img u := by
  intro a k hit
  have lower : initRoPA.toNat ≤ a.toNat ∧ a.toNat+k ≤ initRoPA.toNat + initRoSize :=
    View.inside_iff.mpr hit
  exact wrote.keep (g hit) (.inl (Nat.le_trans below lower.1))

theorem Post.ro (h : Post s t) (g : ReadOnly img s.mem) : ReadOnly img t.mem :=
  keepReadOnly h.writes g

theorem Post.primary (h : Post s t) (gp : s.regs.get 3 = KA.cpuLocal) :
    t.regs.get 18 = cacheSlot := by
  rw [h.address,cache,gp,CpuLocal.primary]

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Next
