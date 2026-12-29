import M0.Runtime.Metadata.Borrow.Encode.Code
import M0.Runtime.Metadata.Borrow.Update.Spec
import M0.Runtime.Metadata.Borrow.Walk.Link

/-! Pointer encoding in PteTrait.from_repr. The raw mask models the
emitted address check. The return target, tag storage, child address,
software flags, and both spill locations are caller parameters. -/
namespace M0.Runtime.Metadata.Borrow.Encode
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open PadIntegral (Read)
open Iris Iris.BI

def guardMask : PAddr := 0xffc00000000003ff
def addressMask : PAddr := 0xffffffffffc00000 >>> 12

def flagBits (flags : BitVec 8) := (flags.setWidth 64 <<< 2) &&& 0x300
def pageBits (pa : PAddr) := (pa >>> 2) &&& addressMask

def encoded (pa : PAddr) (flags : BitVec 8) :=
  (flagBits flags ||| pageBits pa) + 1

def localSP (r : RegMap) := r.get 2 + (-16)
def savedRA (r : RegMap) := localSP r + 8
def slot (r : RegMap) := physical (localSP r)
def link (r : RegMap) := physical (savedRA r)
def saved (s : State) := put (link s.regs) 8 (s.regs.get 1) s.mem
def scratch (s : State) := put (slot s.regs) 8 0 (saved s)

def checked (r : RegMap) (pa : PAddr) (flags : BitVec 8) :=
  let a := ((r.set 2 (localSP r)).set 11 1).set 12 1
  let b := ((a.set 11 pa).set 12 (-1)).set 10 (flags.setWidth 64)
  ((b.set 12 (0xffc0000000000000)).set 12 guardMask).set 12 0

def result (r : RegMap) (pa : PAddr) (flags : BitVec 8) :=
  let a := ((checked r pa flags).set 10 (flags.setWidth 64 <<< 2)).set 12 0xffffffffffc00000
  let b := ((a.set 11 (pa >>> 2)).set 12 addressMask).set 10 (flagBits flags)
  let c := ((b.set 11 (pageBits pa)).set 10 (flagBits flags ||| pageBits pa)).set
    11 (encoded pa flags)
  ((c.set 10 (encoded pa flags)).set 1 (r.get 1)).set 2 (r.get 2)

structure Ready (s : State) (pa : PAddr) (flags : BitVec 8) : Prop where
  tag : Read imageBank s.mem (s.regs.get 10) 1 1
  attrs : Read imageBank s.mem (s.regs.get 10+1) 1 flags
  page : Read imageBank s.mem (s.regs.get 10+8) 8 pa
  check : guardMask &&& pa = 0
  lo : legal (localSP s.regs) 8 imageBank = true
  hi : legal (savedRA s.regs) 8 imageBank = true
  localSlot : Has s.mem (slot s.regs) 8
  linkSlot : Has s.mem (link s.regs) 8
  contiguous : (link s.regs).toNat = (slot s.regs).toNat + 8
  tagAway : apart (link s.regs) 8 (physical (s.regs.get 10)) 1
  attrsAway : apart (link s.regs) 8 (physical (s.regs.get 10+1)) 1
  pageAway : apart (link s.regs) 8 (physical (s.regs.get 10+8)) 8

structure Result (s t : State) (pa : PAddr) (flags : BitVec 8) : Prop where
  regs : t.regs = result s.regs pa flags
  mem : t.mem = scratch s
  out : t.regs.get 10 = encoded pa flags
  stack : t.regs.get 2 = s.regs.get 2
  ra : t.regs.get 1 = s.regs.get 1
  writes : Writes s.mem t.mem (slot s.regs) 16
  keep : ∀ k, k ≠ 10 → k ≠ 11 → k ≠ 12 → t.regs.get k = s.regs.get k

structure Post (z t : State) : Prop extends Result z t KA.bootL2 0x40 where
  value : t.regs.get 10 = kPtr KA.l2PPN ||| 0x100
  cursor : t.regs.get 19 = Walk.cursorAt KA.bootL3 510
  ret : t.regs.get 1 = Update.returnPC
  space : Walk.StackSpace t.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (pa : PAddr) (flags : BitVec 8) : Binary.Contract GF where
  entry := Update.fromReprPC
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Result s t pa flags⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.Encode
