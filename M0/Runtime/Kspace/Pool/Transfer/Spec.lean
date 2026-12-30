import M0.Runtime.Kspace.Pool.Transfer.Code
import M0.Runtime.Metadata.Scan.Route
import M0.Runtime.Stack.Window

/-! One transfer call saves seven registers in a 64-byte frame.
The temporary global allocator frame is popped before a recursive
call. A recursive prefix therefore consumes exactly 64 bytes per
level and needs room for one additional global frame. -/
namespace M0.Runtime.Kspace.Pool.Transfer
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open Report (Word)

def frame (sp : PAddr) := sp + (-64)
def base (sp : PAddr) := physical (frame sp + 8)
def down (sp : PAddr) (n : Nat) := sp + (-BitVec.ofNat 64 (64*n))
def slots : Saves := (Callee.Frame.slots 64).take 7
def places (sp : PAddr) := slots.map (fun c => frame sp + c.2.signExtend 64)
def spills (sp : PAddr) (r : RegMap) := assignments (r.set 2 (frame sp)) slots
def allocSP (sp : PAddr) := frame sp + Miss.frameShift
def allocBase (sp : PAddr) := Callee.Frame.first Miss.Frame.frameSize (allocSP sp)
def ord (k : Nat) := BitVec.ofNat 64 k

structure Slots (sp : PAddr) : Prop where
  ready : (places sp).all (fun v => decide (legal v 8 imageBank = true ∧
    (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical v) 8 = true)) = true
  bounds : (places sp).all (fun v => decide ((base sp).toNat ≤ (physical v).toNat ∧
    (physical v).toNat + 8 ≤ (base sp).toNat + 56)) = true
  apart : (places sp).Pairwise disjoint

structure Layout (sp : PAddr) : Prop extends Slots sp where
  global : Callee.Frame.Layout Miss.Frame.frameSize (allocSP sp)
  low : initStackPA.toNat ≤ (allocBase sp).toNat
  below : (allocBase sp).toNat + 104 ≤ (base sp).toNat
  high : (base sp).toNat + 56 ≤ initStackPA.toNat + initStackSize

structure Args (s : State) (src dst sp : PAddr) (k : Nat) : Prop where
  stack : s.regs.get 2 = sp
  fromPool : s.regs.get 10 = src
  intoPool : s.regs.get 11 = dst
  order : s.regs.get 12 = ord k

def Saved (r : RegMap) (sp : PAddr) (m : Memory) : Prop :=
  ∀ x ∈ slots, PadIntegral.Read imageBank m (frame sp + x.2.signExtend 64) 8 (r.get x.1)

structure Called (s t : State) (src dst sp : PAddr) (k : Nat) : Prop where
  stack : t.regs.get 2 = frame sp
  fromPool : t.regs.get 10 = src
  order : t.regs.get 11 = ord k
  ra : t.regs.get 1 = testPC
  destination : t.regs.get 8 = dst
  requested : t.regs.get 9 = ord k
  source : t.regs.get 19 = src
  gp : t.regs.get 3 = s.regs.get 3
  saved : Saved s.regs sp t.mem
  writes : Writes s.mem t.mem (base sp) 56

structure Descended (s t : State) (src dst sp : PAddr) (k n : Nat) : Prop
    extends Args t src dst (down sp n) (k-n) where
  gp : t.regs.get 3 = s.regs.get 3
  ra : 0 < n → t.regs.get 1 = resumePC
  writes : Writes s.mem t.mem initStackPA initStackSize

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (src dst sp : PAddr) (k n : Nat) : Binary.Contract GF :=
  Segment.contract cpu entry entry descentSites s (fun t => Descended s t src dst sp k n)

end M0.Runtime.Kspace.Pool.Transfer
