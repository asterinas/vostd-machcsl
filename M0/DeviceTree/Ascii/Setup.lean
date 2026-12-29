import M0.Layout.FdtKeys
import M0.DeviceTree.Ascii.Loop
import M0.DeviceTree.Node.Stack

/-! Calling convention and the preheader of the ASCII fast path. All
stack addresses are offsets from the beginning of the initial stack span. -/

namespace M0.Runtime.Ascii
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Stack
open M0.Runtime.Node (one sites blob)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

variable [w : Stack.Window]

structure Call (r : RegMap) (sp out : Nat) (p : PAddr) (n : Nat) : Prop where
  stack : r.get 2 = Stack.addr sp
  target : r.get 10 = Stack.addr out
  ptr : r.get 11 = p
  size : r.get 12 = idx n
  even : (r.get 1).toNat % 2 = 0
  alignSP : sp % 8 = 0
  alignOut : out % 8 = 0
  low : 96 ≤ sp
  before : sp ≤ out
  high : out + 24 ≤ Stack.size

structure Result (r t : RegMap) (st st' : Bytes) (off dst : Nat) (p : PAddr) (n : Nat) : Prop
    extends Kept r t where
  saved : ∀ d : Reg, d = 8 ∨ d = 9 ∨ (18 ≤ d.toNat ∧ d.toNat ≤ 27) → t.get d = r.get d
  ok : read st' dst 8 = 0
  base : read st' (dst+8) 8 = p
  length : read st' (dst+16) 8 = idx n
  kept : ∀ j, (j+96 < off ∨ off ≤ j) → (j < dst ∨ dst+24 ≤ j) → st' j = st j

def enterPC := rv_pc% KA.fromUtf8 [14]

def initialized (r : RegMap) :=
  let x := r.get 12
  let p := r.get 11
  let y := applyWord (· + ·) x (-15)
  let q := applyWord (· + ·) p 7
  let v := if x.ult y then (1 : PAddr) else 0
  let t := (((r.set 13 0).set 15 y).set 14 q).set 16 v
  let a := applyWord (· &&& ·) q (-8)
  let z := applyWord (· + ·) v (-1)
  let t := ((t.set 14 a).set 16 z).set 14 (applyWord (· - ·) a p)
  let t := (t.set 15 (applyWord (· &&& ·) z y)).set 16 (applyWord (· - ·) 0 x)
  let t := (t.set 17 (PcRel.upper (rv_pc% KA.fromUtf8 [23]) FdtKeys.utf8)).set 17 FdtKeys.utf8
  let t := ((t.set 5 4).set 6 0xf0).set 7 0x30
  let t := (((t.set 28 (-0x41)).set 29 (-0x40)).set 30 0xf4).set 31 (-0x71)
  let t := (((t.set 8 2).set 9 3).set 19 0xe0).set 20 0xa0
  (((t.set 21 0xed).set 22 (-0x61)).set 23 0xc).set 24 0xee

theorem initRun (bank : RamBank) (r : RegMap) (st : Bytes) (m : Memory) :
    program.run bank enterPC (frame r st m) 1 = some (leadPC,frame (initialized r) st m) := by
  kernel_rfl

omit w in
theorem initFacts {r : RegMap} {n : Nat} {p : PAddr} (ptr : r.get 11 = p) (size : r.get 12 = idx n)
    (small : n < 2^64) : Cursor (initialized r) p n 0 := by
  refine ⟨ptr,size,rfl,?_,?_,?_⟩
  · change applyWord (· - ·) (applyWord (· &&& ·) (applyWord (· + ·) (r.get 11) 7) (-8))
      (r.get 11) = _
    simp only [applyWord_eq,ptr,delta]
  · let x := r.get 12
    let y := applyWord (· + ·) x (-15)
    let v := if x.ult y then (1 : PAddr) else 0
    change applyWord (· &&& ·) (applyWord (· + ·) v (-1)) y = _
    simp only [v,y,x,applyWord_eq,size]
    exact threshold_eq small
  change applyWord (· - ·) 0#64 (r.get 12) = _
  rw [applyWord_eq,size,BitVec.zero_sub]

theorem scan {bank : RamBank} {r : RegMap} {p : PAddr} {n : Nat} {m : Memory}
    (text : Text bank m p n) (ptr : r.get 11 = p) (size : r.get 12 = idx n)
    (pos : 0 < n) (st : Bytes) :
    ∃ blocks t, program.run bank enterPC (frame r st m) blocks = some (resultPC,frame t st m) ∧
      Kept r t := by
  have a := initRun bank r st m
  obtain ⟨_,_,exec,rest⟩ := loop text (initFacts ptr size text.small) pos st
  have keep : Kept r (initialized r) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨_,_,Program.chain a exec,keep.trans rest⟩

end M0.Runtime.Ascii
