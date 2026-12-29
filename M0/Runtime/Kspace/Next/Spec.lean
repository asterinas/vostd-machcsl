import M0.Layout.PcRel
import M0.Runtime.Kspace.Next.Code
import M0.Runtime.FrameAllocator.WriteLog.Spec
import M0.Runtime.FrameAllocator.Feed.Globals
import M0.Runtime.FrameAllocator.Stack
import M0.Runtime.Init.CpuLocal.Address
import M0.Runtime.Metadata.StackStores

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

structure ImageOK (img : Image) : Prop where
  object : Literal img KA.frameAllocatorRef 8 KA.roStart
  vtable : Literal img (KA.frameAllocatorRef+8) 8 KA.roStart
  method : Literal img (KA.roStart+0x18) 8 allocator

theorem ImageOK.ofFeed {img : Image} (h : Feed.ImageOK img)
    (method : Literal img (KA.roStart+0x18) 8 allocator) : ImageOK img :=
  ⟨h.object,h.vtable,method⟩

structure Ready (s : State) (img : Image) : Prop where
  sp : s.regs.get 2 = Next.sp
  space : Walk.StackSpace s.mem
  ro : ReadOnly img s.mem
  data : ImageOK img

def tableSave : Saves := [(1,104),(8,96),(9,88),(18,80),(19,72),(20,64),(21,56),(22,48),(23,40)]
def allocSave : Saves := [(1,40),(8,32),(9,24),(18,16),(19,8)]

def tableRegs (r : RegMap) := (r.set 1 (entry+8)).set 2 tableSP
def called (r : RegMap) :=
  let q := ((tableRegs r).set 10 (PcRel.upper dispatchPC KA.frameAllocatorRef)).set 10 KA.frameAllocatorRef
  let q := ((q.set 11 KA.roStart).set 10 KA.roStart).set 13 allocator
  ((q.set 11 4096).set 12 4096).set 1 (newTable+40)

def allocRegs (r : RegMap) := (called r).set 2 allocSP

def spills (r : RegMap) :=
  assignments (tableRegs r) tableSave ++ assignments (allocRegs r) allocSave

structure Post (s t : State) : Prop where
  ra : t.regs.get 1 = newTable+40
  sp : t.regs.get 2 = allocSP
  size : t.regs.get 8 = 4096
  sie : t.regs.get 9 = 0
  address : t.regs.get 18 = cache s.regs
  keeps : ∀ k : BitVec 5, k ∉ [1,2,8,9,10,11,12,13,18] → t.regs.get k = s.regs.get k
  saved : ∀ x ∈ spills s.regs, Report.Word t.mem (physical x.1) 8 x.2
  writes : Writes s.mem t.mem (physical allocSP) 160

variable {s t : State} {img : Image}

theorem Ready.ofFramed (ptr : s.regs.get 2 = Next.sp) (stack : Framed s.mem)
    (ro : ReadOnly img s.mem) (data : ImageOK img) : Ready s img := by
  refine ⟨ptr,?_,ro,data⟩
  obtain ⟨head,xs,tail,eq,hi⟩ := stack
  rw [eq]
  intro a hit
  exact ⟨(stackArea xs).read a 8,(FrameAllocator.stackWord hi).mpr
    ((head_word (s := stackArea xs) hit).mpr rfl)⟩

theorem Post.framed (h : Post s t) (g : Framed s.mem) : Framed t.mem :=
  g.keep h.writes.toShape

theorem Post.space (h : Post s t) (g : Walk.StackSpace s.mem) : Walk.StackSpace t.mem :=
  fun hit => h.writes.has (g hit)

theorem Post.ro (h : Post s t) (g : ReadOnly img s.mem) : ReadOnly img t.mem := by
  intro a k hit
  have lower : initRoPA.toNat ≤ a.toNat ∧ a.toNat+k ≤ initRoPA.toNat + initRoSize :=
    View.inside_iff.mpr hit
  exact h.writes.keep (g hit) (.inl (Nat.le_trans (by decide +kernel) lower.1))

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
