import M0.Runtime.Allocation.StringStart
import M0.DeviceTree.Node.NamePop

/-! The checked UTF-8 result is a pair (ptr, size). The return address
stored immediately above the result survives validation. -/

namespace M0.Runtime.Allocation.Processors.AsStr
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

def checkPC := rv_pc% KA.nodeString [20]
def trimPC := rv_pc% KA.nodeString [17]
def popPC := rv_pc% KA.nodeString [10]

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
      some ((rv_pc% KA.nodeString [13]),frame (u.set 10 0) st' m) := by
    rw [one Blocks.nodeString_at7]
    simp only [sites,Blocks.nodeString_at7,basic,Option.getD_some]
    rw [Ascii.restore c 10 off 0 (rv_pc% KA.nodeString [8]) 0 stack a.aligned (by omega) valid.ok]
    rfl
  refine ⟨Program.chain (n := 1) check ?_,?_⟩
  · rw [one Blocks.nodeString_at13]
    simp only [sites,Blocks.nodeString_at13,basic,Option.getD_some]
    rw [Ascii.restore c 10 off 8 (rv_pc% KA.nodeString [14]) p (by exact stack)
      a.aligned (by omega) valid.base,
      Ascii.restore c 14 off 16 (rv_pc% KA.nodeString [15]) (idx n) (by exact stack)
      a.aligned (by omega) valid.length]
    rfl
  have eq : read st' (off+24) 8 = read (saved r st off) (off+24) 8 :=
    Allocation.read_ext _ _ _ _ fun j _ => valid.kept (off+24+j) (by omega) (by omega)
  rw [eq,saved,read_write]

def returnPC (empty : Bool) := if empty then (rv_pc% KA.nodeString [59]) else popPC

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
  · rw [one Blocks.nodeString_at10]
    simp only [sites,Blocks.nodeString_at10,basic,Option.getD_some]
    rw [Ascii.restore c 1 off 24 (rv_pc% KA.nodeString [11]) (r.get 1) stack a.aligned (by omega) link,
        core (rv_pc% KA.nodeString [12]) 2 (applyWord (· + ·) (u.get 2) 32),top]
    conv => rhs; arg 1; arg 1; rw [← ret]
    rfl
  rw [one Blocks.nodeString_at59]
  simp only [sites,Blocks.nodeString_at59,basic,Option.getD_some]
  rw [core (rv_pc% KA.nodeString [60]) 11 0,
      Ascii.restore c 1 off 24 (rv_pc% KA.nodeString [61]) (r.get 1) (by exact stack) a.aligned
        (by omega) link,
      core (rv_pc% KA.nodeString [62]) 2 (applyWord (· + ·) (u.get 2) 32),top]
  conv => rhs; arg 1; arg 1; rw [← ret]
  rfl

end M0.Runtime.Allocation.Processors.AsStr
