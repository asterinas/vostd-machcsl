import M0.Runtime.Metadata.Borrow.Follow.Code
import M0.Runtime.Metadata.Borrow.Descend.Spec

/-! An installed pointer is decoded before loading a child slot. The
slot is a separate full doubleword even when only its low byte is tested.
A valid leaf leads to the collision branch, never to the ordinary SD. -/
namespace M0.Runtime.Metadata.Borrow.Follow
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Reserve (Level)
open Descend (offset cursor address destReg shift)
open Iris
open PadIntegral (Read)

def unpack (r : RegMap) (a : PAddr) :=
  let u := (r.set 11 0).set 10 (r.get 10 <<< 2)
  u.set 8 (direct a)

def result (r : RegMap) (a : PAddr) (l : Level) (pte : PAddr) :=
  let t := (unpack r a).set 10 (r.get 18 >>> shift l)
  let o := offset (r.get 18) l
  let p := cursor a (r.get 18) l
  match l with
  | .last => ((t.set 10 o).set 8 p).set 10 (pte &&& 1)
  | _ => (((t.set 26 o).set 26 p).set 10 pte).set 11 (pte &&& 1)

structure Ready (bank : RamBank) (s : State) (a : PAddr) (l : Level) : Prop where
  pointer : s.regs.get 10 &&& 14 = 0
  decoded : Setup.ppnMask &&& (s.regs.get 10 <<< 2) = a
  linear : s.regs.get 23 = Setup.direct
  indexMask : s.regs.get 27 = Setup.indexMask
  mask : Read bank s.mem (s.regs.get 2 + 88) 8 Setup.ppnMask
  addr : physical (cursor a (s.regs.get 18) l) = address a (s.regs.get 18) l
  access : legal (cursor a (s.regs.get 18) l) 8 bank = true
  away : apart (address a (s.regs.get 18) l) 8 (physical (s.regs.get 2 + 88)) 8

structure Post (s t : State) (a : PAddr) (l : Level) (pte : PAddr) : Prop where
  regs : t.regs = result s.regs a l pte
  mem : t.mem = s.mem
  slot : t.regs.get (destReg l) = cursor a (s.regs.get 18) l
  mask : t.regs.get 27 = s.regs.get 27
  keeps : ∀ i : BitVec 5, i ∉ [8,10,11,26] → t.regs.get i = s.regs.get i
  word : l ≠ .last → t.regs.get 10 = pte

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (l : Level) (pte : PAddr) : Binary.Contract GF :=
  Segment.Cell.contract cpu (entry l) (dest l pte) (sites l) s
    (address a (s.regs.get 18) l) pte pte (fun t => Post s t a l pte)

end M0.Runtime.Metadata.Borrow.Follow
