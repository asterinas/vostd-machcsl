import M0.Runtime.Allocation.StringStart
import M0.DeviceTree.Node.NamePop

/-! The checked UTF-8 result is a pair (ptr, size). The return address
stored immediately above the result survives validation. -/

namespace M0.Runtime.Allocation.Processors.AsStr
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

def checkPC := KA.nodeString + 0x2e
def trimPC := KA.nodeString + 0x28
def popPC := KA.nodeString + 0x18

def loaded (r : RegMap) (p : PAddr) (n : Nat) :=
  (((r.set 10 0).set 10 p).set 14 (idx n)).set 12 (-64)

def restored (r : RegMap) (ra : PAddr) (off : Nat) := (r.set 1 ra).set 2 (loc (off+32))

variable {r : RegMap} {st : Bytes} {m : Memory} {p : PAddr} {off prop n : Nat}

variable {u : RegMap} {st' : Bytes}

theorem result (c : Context) (a : Args r st off prop p n) (m : Memory)
    (valid : Ascii.Result (call r off p n) u (saved r st off) st' off off p n) :
    program.run c.bank returned (frame u st' m) 2 =
      some (checkPC,frame (loaded u p n) st' m) ∧ read st' (off+24) 8 = r.get 1 := by
  have stack : u.get 2 = loc off := valid.sp
  have high := a.high
  have before := a.before
  have check : program.run c.bank returned (frame u st' m) 1 =
      some (KA.nodeString + 0x1e,frame (u.set 10 0) st' m) := by
    rw [one Blocks.b427]
    simp only [sites,Blocks.b427,basic,Option.getD_some]
    rw [Ascii.restore c 10 off 0 (KA.nodeString+0x14) 0 stack a.aligned (by omega) valid.ok]
    rfl
  refine ⟨Program.chain (n := 1) check ?_,?_⟩
  · rw [one Blocks.b429]
    simp only [sites,Blocks.b429,basic,Option.getD_some]
    rw [Ascii.restore c 10 off 8 (KA.nodeString+0x20) p (by exact stack)
      a.aligned (by omega) valid.base,
      Ascii.restore c 14 off 16 (KA.nodeString+0x22) (idx n) (by exact stack)
      a.aligned (by omega) valid.length]
    rfl
  have eq : read st' (off+24) 8 = read (saved r st off) (off+24) 8 :=
    Allocation.read_ext _ _ _ _ fun j _ => valid.kept (off+24+j) (by omega) (by omega)
  rw [eq,saved,read_write]

def returnPC (empty : Bool) := if empty then KA.nodeString + 0xa2 else popPC

def prepare (r : RegMap) (empty : Bool) := if empty then r.set 11 0 else r

theorem pop (c : Context) (a : Args r st off prop p n) (m : Memory) (empty : Bool)
    (stack : u.get 2 = loc off) (link : read st' (off+24) 8 = r.get 1) :
    program.run c.bank (returnPC empty) (frame u st' m) 1 =
      some (r.get 1,frame (restored (prepare u empty) (r.get 1) off) st' m) := by
  have high := a.high
  have before := a.before
  have top : applyWord (· + ·) (u.get 2) 32 = loc (off+32) := by
    rw [applyWord_eq,stack]
    exact Node.Stack.plus off 32
  have ret : withWord (r.get 1) (fun x => jumpPc (x + 0#64)) = r.get 1 := by
    rw [withWord_eq,BitVec.add_zero,Ascii.jump_eq a.ret]
  cases empty
  · rw [one Blocks.b428]
    simp only [sites,Blocks.b428,basic,Option.getD_some]
    rw [Ascii.restore c 1 off 24 (KA.nodeString+0x1a) (r.get 1) stack a.aligned (by omega) link,
        core (KA.nodeString+0x1c) 2 (applyWord (· + ·) (u.get 2) 32),top]
    conv => rhs; arg 1; arg 1; rw [← ret]
    rfl
  rw [one Blocks.b825]
  simp only [sites,Blocks.b825,basic,Option.getD_some]
  rw [core (KA.nodeString+0xa4) 11 0,
      Ascii.restore c 1 off 24 (KA.nodeString+0xa6) (r.get 1) (by exact stack) a.aligned
        (by omega) link,
      core (KA.nodeString+0xa8) 2 (applyWord (· + ·) (u.get 2) 32),top]
  conv => rhs; arg 1; arg 1; rw [← ret]
  rfl

end M0.Runtime.Allocation.Processors.AsStr
