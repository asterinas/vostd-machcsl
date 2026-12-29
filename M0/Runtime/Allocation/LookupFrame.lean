import M0.DeviceTree.Node.Utf8
import M0.DeviceTree.Node.Item

/-! Stack layout shared by the four calls of the CPU property lookup.
The caller uses two stack heights and three different result slots.
The input node is the same 112-byte record in all cases. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

def desc := 0x3e38

structure Layout (off out : Nat) : Prop where
  low : 192 ≤ off
  aligned : off % 8 = 0
  before : off+192 ≤ 0x3d20
  slot : off+192 ≤ out
  target : out % 8 = 0
  fits : out+32 ≤ 0x3ee8
  separate : out+32 ≤ desc ∨ desc+112 ≤ out

structure Source (st : Bytes) (pa : PAddr) (dt : File) (j : Nat) : Prop where
  tree : read st (desc+72) 8 = KA.deviceTree
  slice : Slice st (desc+80) pa dt j

def pushed (r : RegMap) (off : Nat) := r.set 2 (addr off)

def spill (r : RegMap) (st : Bytes) (off : Nat) :=
  let st := write st (off+184) 8 (r.get 1)
  let st := write st (off+176) 8 (r.get 8)
  let st := write st (off+168) 8 (r.get 9)
  let st := write st (off+160) 8 (r.get 18)
  let st := write st (off+152) 8 (r.get 19)
  let st := write st (off+144) 8 (r.get 20)
  let st := write st (off+136) 8 (r.get 21)
  let st := write st (off+128) 8 (r.get 22)
  let st := write st (off+120) 8 (r.get 23)
  let st := write st (off+112) 8 (r.get 24)
  st

structure Slots (r : RegMap) (st : Bytes) (off : Nat) : Prop where
  r1 : read st (off+184) 8 = r.get 1
  r8 : read st (off+176) 8 = r.get 8
  r9 : read st (off+168) 8 = r.get 9
  r18 : read st (off+160) 8 = r.get 18
  r19 : read st (off+152) 8 = r.get 19
  r20 : read st (off+144) 8 = r.get 20
  r21 : read st (off+136) 8 = r.get 21
  r22 : read st (off+128) 8 = r.get 22
  r23 : read st (off+120) 8 = r.get 23
  r24 : read st (off+112) 8 = r.get 24

def nextSites (k : Nat) := (sites Blocks.cpuProperty_at0).drop k

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

theorem slots (r : RegMap) (st : Bytes) (off : Nat) : Slots r (spill r st off) off := by
  constructor <;> simp (disch := omega) only [spill,Node.read_write,Node.read_other]

theorem spillKeep {d : Nat} (r : RegMap) (st : Bytes) (h : off+192 ≤ d) :
    spill r st off d = st d := by
  unfold spill
  repeat' rw [write,ite_eq_right (by omega)]

theorem push (c : Runtime.Stack.Context) (layout : Layout off out) (m : Memory) (st : Bytes)
    (sp : r.get 2 = addr (off+192)) :
    program.run c.bank KA.cpuProperty (frame r st m) 1 =
      Early.run (rv_pc% KA.cpuProperty [11]) (frame (pushed r off) (spill r st off) m) (nextSites 11) c.bank := by
  have before := layout.before
  have hi : 0x3d20 ≤ Runtime.Stack.size := by decide +kernel
  have top : applyWord (· + ·) (r.get 2) (-192) = addr off := by
    rw [applyWord_eq,sp,← Runtime.Stack.plus,BitVec.add_assoc]
    rw [show BitVec.ofNat 64 192 + (-192) = 0#64 by decide,BitVec.add_zero]
  have base : (pushed r off).get 2 = addr off := rfl
  rw [one Blocks.cpuProperty_at0]
  simp only [sites,Blocks.cpuProperty_at0,basic,Option.getD_some]
  rw [Runtime.Stack.core (rv_pc% KA.cpuProperty [1]) 2 (applyWord (· + ·) (r.get 2) (-192)),top]
  change Early.run _ (frame (pushed r off) st m) _ _ = _
  rw [Ascii.saveAt c 2 1 off 184 (rv_pc% KA.cpuProperty [2]) base layout.aligned (by omega),
      Ascii.saveAt c 2 8 off 176 (rv_pc% KA.cpuProperty [3]) base layout.aligned (by omega),
      Ascii.saveAt c 2 9 off 168 (rv_pc% KA.cpuProperty [4]) base layout.aligned (by omega),
      Ascii.saveAt c 2 18 off 160 (rv_pc% KA.cpuProperty [5]) base layout.aligned (by omega),
      Ascii.saveAt c 2 19 off 152 (rv_pc% KA.cpuProperty [6]) base layout.aligned (by omega),
      Ascii.saveAt c 2 20 off 144 (rv_pc% KA.cpuProperty [7]) base layout.aligned (by omega),
      Ascii.saveAt c 2 21 off 136 (rv_pc% KA.cpuProperty [8]) base layout.aligned (by omega),
      Ascii.saveAt c 2 22 off 128 (rv_pc% KA.cpuProperty [9]) base layout.aligned (by omega),
      Ascii.saveAt c 2 23 off 120 (rv_pc% KA.cpuProperty [10]) base layout.aligned (by omega),
      Ascii.saveAt c 2 24 off 112 (rv_pc% KA.cpuProperty [11]) base layout.aligned (by omega)]
  rfl

end M0.Runtime.Allocation.Processors.Lookup
