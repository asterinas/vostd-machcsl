import M0.Runtime.Allocation.CountSearch
import M0.DeviceTree.Ascii.Run

/-! Calling core::str::from_utf8 inside NodeProperty::as_str.
The same compiled subroutine handles status, mmu-type and device_type
in distinct stack frames. -/

namespace M0.Runtime.Allocation.Processors.AsStr
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

abbrev loc := Node.Stack.addr
abbrev idx := Ascii.idx
abbrev atByte := Ascii.atByte

def returned := rv_pc% KA.nodeString [7]

def saved (r : RegMap) (st : Bytes) (off : Nat) := write st (off+24) 8 (r.get 1)

def call (r : RegMap) (off : Nat) (p : PAddr) (n : Nat) :=
  let q := ((r.set 2 (loc off)).set 11 p).set 12 (idx n)
  ((q.set 10 (loc off)).set 1 ((rv_pc% KA.nodeString [5])+0x4000)).set 1 returned

structure Args (r : RegMap) (st : Bytes) (off prop : Nat) (p : PAddr) (n : Nat) : Prop where
  stack : r.get 2 = loc (off+32)
  arg : r.get 10 = loc prop
  aligned : off % 8 = 0
  low : 96 ≤ off
  before : off+32 ≤ prop
  alignArg : prop % 8 = 0
  high : prop+32 ≤ initStackSize
  ret : (r.get 1).toNat % 2 = 0
  ptr : read st (prop+16) 8 = p
  len : read st (prop+24) 8 = idx n

variable {r : RegMap} {st : Bytes} {m : Memory} {p : PAddr} {off prop n : Nat}

theorem Args.call (a : Args r st off prop p n) : Ascii.Call (AsStr.call r off p n) off off p n := by
  have := a.high
  have := a.before
  exact ⟨rfl,rfl,rfl,rfl,by change returned.toNat % 2 = 0; decide +kernel,
    a.aligned,a.aligned,a.low,Nat.le_refl _,by change off+24 ≤ initStackSize; omega⟩

theorem start (c : Context) (a : Args r st off prop p n) (m : Memory) :
    program.run c.bank KA.nodeString (frame r st m) 1 =
      some (KA.fromUtf8,frame (call r off p n) (saved r st off) m) := by
  have high := a.high
  have before := a.before
  have aligned := a.aligned
  have aa := a.alignArg
  have sa := Node.Stack.slot (off+24) (by omega) (by omega)
  have s₁ := Node.Stack.slot (prop+16) (by omega) (by omega)
  have s₂ := Node.Stack.slot (prop+24) (by omega) (by omega)
  let q := r.set 2 (loc off)
  have sp : applyWord (· + ·) (r.get 2) (-32) = loc off := by
    rw [applyWord_eq,a.stack]
    change Node.Stack.addr (off+32) + -BitVec.ofNat 64 32 = Node.Stack.addr off
    rw [← Node.Stack.plus,← BitVec.sub_eq_add_neg,BitVec.add_sub_cancel]
  have link : effective q 2 24 = loc (off+24) := Node.Stack.plus off 24
  have one : effective q 10 16 = loc (prop+16) := by
    change r.get 10 + BitVec.signExtend 64 (16#12) = _
    rw [a.arg]
    exact Node.Stack.plus prop 16
  have two : effective (q.set 11 p) 10 24 = loc (prop+24) := by
    change r.get 10 + BitVec.signExtend 64 (24#12) = _
    rw [a.arg]
    exact Node.Stack.plus prop 24
  have base : read (saved r st off) (prop+16) 8 = p :=
    (read_other _ _ _ _ (by omega)).trans a.ptr
  have len : read (saved r st off) (prop+24) 8 = idx n :=
    (read_other _ _ _ _ (by omega)).trans a.len
  rw [Node.one Blocks.nodeString_at0]
  simp only [sites,Blocks.nodeString_at0,basic,Option.getD_some]
  rw [core (rv_pc% KA.nodeString [1]) 2 (applyWord (· + ·) (r.get 2) (-32)),sp,
    stackStore c .sd 2 1 24 (loc (off+24)) (rv_pc% KA.nodeString [2]) (off+24) link
      (hl := sa.valid) (hc := sa.covered) (ho := sa.index)]
  change Early.run _ (frame q (saved r st off) m) _ _ = _
  rw [stackLoad c .ld 11 10 16 (loc (prop+16)) (rv_pc% KA.nodeString [3]) (prop+16) one
    (hl := s₁.valid) (hc := s₁.covered) (ho := s₁.index)]
  simp only [Load.extend,Load.width,base]
  rw [stackLoad c .ld 12 10 24 (loc (prop+24)) (rv_pc% KA.nodeString [4]) (prop+24) two
    (hl := s₂.valid) (hc := s₂.covered) (ho := s₂.index)]
  simp only [Load.extend,Load.width,len]
  unfold q
  rw [core (rv_pc% KA.nodeString [5]) 10 (applyWord (· + ·) 0#64 (loc off)),
    applyWord_eq,BitVec.zero_add]
  rfl

end M0.Runtime.Allocation.Processors.AsStr
