import M0.Runtime.Kspace.Pool.Detach.Spec
import M0.Runtime.FrameAllocator.PushFront.Links

/-! The machine writes six doublewords. The second is either the
bucket tail or the new head's backward link. The two stores that
disconnect the old head use the same layout as insertion. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Insertion (field)
open Lists (front)

def point (base : PAddr) (k : Nat) (xs : List PAddr) (m : Memory) :=
  put (field base k 0) 8 (front xs) m

def repair (base : PAddr) (b : BootConfig) (k : Nat) (xs : List PAddr) (m : Memory) :=
  put (backPA b k xs base) 8 0 (point base k xs m)

def unlink (base : PAddr) (b : BootConfig) (k : Nat) (a : PAddr) (xs : List PAddr) (m : Memory) :=
  PushFront.links b a (repair base b k xs m)

def shorten (base : PAddr) (b : BootConfig) (k : Nat) (a : PAddr) (xs : List PAddr) (m : Memory) :=
  put (field base k 16) 8 (BitVec.ofNat 64 xs.length) (unlink base b k a xs m)

def detach (base : PAddr) (b : BootConfig) (k : Nat) (a : PAddr) (xs : List PAddr) (m : Memory) :=
  put (Slot.pa b a 7) 8 0 (shorten base b k a xs m)

def loaded (base : PAddr) (s : State) (k : Nat) (a : PAddr) :=
  ((s.set 17 (BitVec.ofNat 64 k <<< 5)).set 11 (Insertion.bucketVA base k)).set 12 (Unused.cursor a)

def peeked (base : PAddr) (s : State) (k : Nat) (a : PAddr) (xs : List PAddr) :=
  ((loaded base s k a).set 14 0).set 15 (front xs)

def pointed (base : PAddr) (s : State) (k : Nat) (a : PAddr) (xs : List PAddr) : State :=
  let r := (peeked base s k a xs).regs
  ⟨((r.set 16 (Insertion.bucketVA base k)).set 13 1).set 16 (Insertion.bucketVA base k),point base k xs s.mem⟩

def shifted (base : PAddr) (s : State) (k : Nat) (a : PAddr) (xs : List PAddr) : State :=
  let t := pointed base s k a xs
  let r := match xs with
    | [] => t.regs
    | y::_ => t.regs.set 16 (Unused.cursor y)
  ⟨r.set 19 (1 <<< 51),t.mem⟩

def fixed (base : PAddr) (b : BootConfig) (s : State) (k : Nat) (a : PAddr) (xs : List PAddr) : State :=
  ⟨(shifted base s k a xs).regs,repair base b k xs s.mem⟩

def cleared (base : PAddr) (b : BootConfig) (s : State) (k : Nat) (a : PAddr) (xs : List PAddr) : State :=
  ⟨(shifted base s k a xs).regs,unlink base b k a xs s.mem⟩

end M0.Runtime.Kspace.Pool.Detach
