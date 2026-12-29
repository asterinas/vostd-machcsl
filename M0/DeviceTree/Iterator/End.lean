import M0.DeviceTree.Iterator.Skip
import M0.DeviceTree.Iterator.EndRestore

/-! An active child iterator with a non-child token terminates.
The return value is an Option in memory. The first word of this object
is cleared while the iterator's stop flag is set to one. -/

namespace M0.Runtime.Iterator
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites read_write read_away)
open M0.Runtime.Node.Property (Slice Reader address token available available_eq loadSlot)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable [win : Stack.Window]
variable {r u : RegMap} {st : Bytes} {m : Memory} {pa : PAddr} {dt : File}
  {sp out cursor j tok : Nat}

/-- END_NODE and END end the scan. A property at this position is also
a non-child token for the machine code. No claim is made about validity
of a tree containing a property after its children. -/
def Stop (dt : File) (j : Nat) : Prop :=
  token dt j = 2 ∨ token dt j = 3 ∨ token dt j = 9

def endRegs (r : RegMap) (v len : PAddr) (tok : Nat) :=
  ((frontRegs r v len tok).set 11 (BitVec.ofNat 64 tok)).set 10 1

theorem endBranch (c : Context) (r : RegMap) (st : Bytes) (m : Memory)
    (v len : PAddr) (stop : tok = 2 ∨ tok = 3 ∨ tok = 9) :
    program.run c.bank (rv_pc% KA.fdtChild [44]) (frame (frontRegs r v len tok) st m) 1 =
      some ((rv_pc% KA.fdtChild [72]),frame (endRegs r v len tok) st m) := by
  rw [one Blocks.fdtChild_at44]
  simp only [sites,Blocks.fdtChild_at44,basic,Option.getD_some]
  rcases stop with rfl | rfl | rfl <;> rfl

/-- All bytes outside the five saves, the output word and the flag
remain byte-for-byte equal. In particular the input slice did not move. -/
def Kept (st st' : Bytes) (sp out cursor : Nat) : Prop :=
  ∀ k, (k+40 < sp ∨ sp ≤ k) → (k < out ∨ out+8 ≤ k) → k ≠ cursor+72 → st' k = st k

structure EndResult (r t : RegMap) (st st' : Bytes) (sp out cursor : Nat)
    (pa : PAddr) (dt : File) (j : Nat) : Prop where
  abi : Node.Property.Returned r t
  empty : Early.read st' out 8 = 0
  flag : st' (cursor+72) = 1
  slice : Slice st' cursor pa dt j
  kept : Kept st st' sp out cursor

omit win in
private theorem quiet {d i : Reg} (h : 20 ≤ d.toNat) (b : i.toNat < 20)
    (r : RegMap) (v : PAddr) : r.set i v d = r d :=
  RegMap.set_other _ _ _ _ (by intro e; subst d; omega)

theorem returned (args : Call r sp out cursor) (v len : PAddr) (tok : Nat) :
    Node.Property.Returned r (restored (endRegs r v len tok) r sp) := by
  refine ⟨rfl,args.stack.symm,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro d lo _
  by_cases h : d = 19
  · subst d; rfl
  have ge : 20 ≤ d.toNat := by
    apply Nat.le_of_not_gt
    intro bad
    exact h (BitVec.eq_of_toNat_eq (by change d.toNat = 19; omega))
  simp (disch := decide) only [restored,endRegs,frontRegs,between,peekRegs,lengthRegs,
    firstCall,activeRegs,savedRegs,Node.Property.push,RegMap.get,quiet ge]

theorem kept (layout : Layout sp out cursor) (r : RegMap) (st : Bytes) :
    Kept st (stopped (spill r st sp) out cursor) sp out cursor := by
  have := layout.low
  intro k stack dst flag
  unfold stopped spill Node.Property.stack
  repeat' rw [write,ite_eq_right (by omega)]

theorem endResult (layout : Layout sp out cursor) (args : Call r sp out cursor)
    (src : Slice st cursor pa dt j) (v len : PAddr) (tok : Nat) :
    EndResult r (restored (endRegs r v len tok) r sp) st
      (stopped (spill r st sp) out cursor) sp out cursor pa dt j := by
  have := layout.separate
  have s := spillSlice layout src r
  refine ⟨returned args v len tok,read_write ..,?_,?_,kept layout r st⟩
  · rw [stopped,write,ite_eq_right (by omega),write,ite_eq_left (by omega),Nat.sub_self]
    rfl
  constructor <;> simp (disch := omega) only [stopped,read_away,s.ptr,s.len]

/-- The number of linked blocks includes every skipped NOP. The
entire memory suffix, including the DTB, is preserved. -/
theorem endRun (c : Context) (reader : Reader c.bank m pa dt)
    (layout : Layout sp out cursor) (args : Call r sp out cursor)
    (slice : Slice st cursor pa dt j) (active : st (cursor+72) = 0)
    {k : Nat} (skip : Skipped dt j k) (room : k+4 ≤ Fdt.word dt 36) (stop : Stop dt k) :
    ∃ n t mid st', program.run c.bank KA.fdtChild (frame r st m) n =
      some (r.get 1,frame t st' m) ∧ Away st mid cursor ∧
      EndResult r t mid st' sp out cursor pa dt k := by
  let v := address pa dt k
  let len := Node.Property.available dt k
  let u := endRegs r v len (token dt k)
  obtain ⟨_,mid,start,src,off⟩ := front c reader layout args slice active skip room (.inr stop)
  let stk := spill r mid sp
  have stack : u.get 2 = addr (sp-64) := by
    have := layout.low
    exact Node.Property.pushed (r := r) (by rw [Nat.sub_add_cancel this]; exact args.stack)
  have test := endBranch c r stk m v len stop
  have markFlag := mark c m stk layout (u := u) (by exact args.buf) (by exact args.slice) rfl
  have finish := pop c m layout stack args.even (endSpills layout r mid)
  exact ⟨_,_,mid,_,Program.chain start (Program.chain test (Program.chain markFlag finish)),
    off,endResult layout args src v len (token dt k)⟩

end M0.Runtime.Iterator
