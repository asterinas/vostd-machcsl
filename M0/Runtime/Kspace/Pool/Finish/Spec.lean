import M0.Runtime.Kspace.Pool.Finish.Image
import M0.Runtime.FrameAllocator.Buddy.Block
import M0.Runtime.FrameAllocator.Enlist.Spec
import M0.Runtime.Metadata.Callee.Pop
import M0.Runtime.FrameAllocator.Insertion.PoolSet

/-! A caller may supply any aligned allocation head, stack frame and
requested order below 32. The counter arithmetic is modular. A separate
consequence gives natural subtraction under the usual byte budget. -/
namespace M0.Runtime.Kspace.Pool.Finish
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

structure Dispatch (m : Memory) : Prop where
  destructor : Word m (physical Enlist.table) 8 0
  callback : Word m (physical (Enlist.table + 32)) 8 KA.onDrop

theorem ImageOK.dispatch {img : Image} {m : Memory} (h : ImageOK img) (ro : ReadOnly img m) :
    Dispatch m := ⟨h.destructor.word ro,h.callback.word ro⟩

namespace Drop

def frame (sp : PAddr) := sp + (-48)
def base (sp : PAddr) := physical (frame sp + 8)
def slots : Saves := [(1,40),(8,32),(9,24)]
def places (sp : PAddr) :=
  [frame sp + 40,frame sp + 32,frame sp + 24,frame sp + 8,frame sp + 16]

structure Layout (sp : PAddr) : Prop where
  ready : (places sp).all (fun v => decide (legal v 8 imageBank = true ∧
    (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical v) 8 = true)) = true
  bounds : (places sp).all (fun v => decide ((base sp).toNat ≤ (physical v).toNat ∧
    (physical v).toNat + 8 ≤ (base sp).toNat + 40)) = true
  apart : (places sp).Pairwise disjoint
  below : (base sp).toNat + 40 ≤ initRoPA.toNat

structure Ready (b : BootConfig) (s : State) (a sp ret : PAddr) : Prop where
  spAt : s.regs.get 2 = sp
  ra : jumpPc (s.regs.get 1) = ret
  cursor : s.regs.get 10 = Unused.cursor a
  frame : Slot.Frame b a
  ref : Word s.mem (Slot.pa b a 5) 8 0
  table : Word s.mem (Slot.pa b a 6) 8 Enlist.table
  space : Walk.StackSpace s.mem
  layout : Layout sp
  dispatch : Dispatch s.mem

structure Post (b : BootConfig) (s t : State) (a sp : PAddr) : Prop where
  keeps : ∀ i : BitVec 5, i ∉ [10,11,12,13] → t.regs.get i = s.regs.get i
  unused : Word t.mem (Slot.pa b a 5) 8 (-1)
  start : Word t.mem (base sp) 8 (a + Setup.direct)
  stop : Word t.mem (physical (frame sp + 16)) 8 (a + Setup.direct + 4096)
  writes : ∃ m, Writes s.mem m (base sp) 40 ∧ t.mem = put (Slot.pa b a 5) 8 (-1) m

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a sp ret : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := ret
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t a sp⌝ ∗ t.own cpu

end Drop

structure Ready (b : BootConfig) (s : State) (split : Bool) (req : Nat)
    (a sp total : PAddr) (base : PAddr := Buddy.set) (cap : Nat := 32) : Prop where
  small : req < 32
  spAt : s.regs.get 2 = sp
  requested : s.regs.get 9 = BitVec.ofNat 64 req
  cursor : s.regs.get 20 = Unused.cursor a
  branch : if split then s.regs.get 19 = a ∧ PadIntegral.Read imageBank s.mem (sp+8) 8 base
    else s.regs.get 19 + s.regs.get 11 = a ∧ s.regs.get 10 = base
  frame : Slot.Frame b a
  amount : Word s.mem (Insertion.totalPA base cap) 8 total
  ref : Word s.mem (Slot.pa b a 5) 8 (-2)
  table : Word s.mem (Slot.pa b a 6) 8 Enlist.table
  space : Walk.StackSpace s.mem
  layout : Drop.Layout sp
  dispatch : Dispatch s.mem

structure Post (b : BootConfig) (s t : State) (req : Nat) (a sp total : PAddr) (base : PAddr := Buddy.set) (cap : Nat := 32) : Prop where
  address : t.regs.get 19 = a
  spAt : t.regs.get 2 = sp
  gp : t.regs.get 3 = s.regs.get 3
  keeps : ∀ i : BitVec 5, i ∉ [1,10,11,12,13,19] → t.regs.get i = s.regs.get i
  amount : Word t.mem (Insertion.totalPA base cap) 8 (total - Buddy.size req)
  unused : Word t.mem (Slot.pa b a 5) 8 (-1)
  table : Word t.mem (Slot.pa b a 6) 8 Enlist.table
  shape : Shape s.mem t.mem
  keep : ∀ {q n x}, Word s.mem q n x → apart (Insertion.totalPA base cap) 8 q n →
    apart (Slot.pa b a 5) 8 q n → apart (Drop.base sp) 40 q n → Word t.mem q n x

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (split : Bool) (req : Nat)
    (a sp total : PAddr) : Binary.Contract GF where
  entry := entry split
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t req a sp total⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Finish
