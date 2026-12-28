import M0.DeviceTree.Node.Store

/-! The property decoder returns pointer/length pairs for the name
and the payload. Only its frame, the input cursor and the output
record change. The statement also tracks all ABI-preserved registers. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def changed (r : RegMap) (st : Bytes) (base dst : Nat) (v len : PAddr) (x : Four) :=
  updatedStack (stack r st base) v len x dst

section
variable [win : Runtime.Stack.Window]

structure Call (r : RegMap) (base out dst : Nat) : Prop where
  sp : r.get 2 = Runtime.Stack.addr (base+64)
  buf : r.get 10 = Runtime.Stack.addr out
  slice : r.get 11 = Runtime.Stack.addr dst
  tree : r.get 12 = KA.deviceTree
  even : (r.get 1).toNat % 2 = 0

structure Returned (r t : RegMap) : Prop where
  ra : t.get 1 = r.get 1
  sp : t.get 2 = r.get 2
  gp : t.get 3 = r.get 3
  tp : t.get 4 = r.get 4
  s0 : t.get 8 = r.get 8
  s1 : t.get 9 = r.get 9
  s2 : t.get 18 = r.get 18
  saved : ∀ d : Reg, 19 ≤ d.toNat → d.toNat ≤ 27 → t.get d = r.get d

structure Values (st : Bytes) (out dst : Nat) (v len : PAddr) (x : Four)
    (name : PAddr) (n : Nat) : Prop where
  ptr : read st dst 8 = following v x
  left : read st (dst+8) 8 = remaining len x
  key : read st out 8 = name
  count : read st (out+8) 8 = Name.index n
  payload : read st (out+16) 8 = v+12
  bytes : read st (out+24) 8 = BitVec.setWidth 64 x.value

def Kept (st st' : Bytes) (base out dst : Nat) : Prop :=
  ∀ j, (j+128 < base ∨ base+64 ≤ j) → (j < out ∨ out+32 ≤ j) → (j < dst ∨ dst+16 ≤ j) →
    st' j = st j

omit win in
private theorem quiet {d i : Reg} (h : 19 ≤ d.toNat) (b : i.toNat < 19)
    (r : RegMap) (v : PAddr) : r.set i v d = r d :=
  RegMap.set_other _ _ _ _ (by intro e; subst d; omega)

omit win in
theorem strQuiet (r : RegMap) (v len : PAddr) (x y : Four)
    {d : Reg} (hd : 19 ≤ d.toNat) : (strRegs r v len x y).get d = r.get d := by
  simp (disch := decide) only [strRegs, writeRegs, pending, nameRead, nameParts, nameWord,
    lengthRead, valueSize, beginSize, fullRegs, tagRegs, lengthRegs, push, RegMap.get, quiet hd]

variable {base out dst : Nat} {r t : RegMap} {v len : PAddr} {x y : Four}
  {st st' : Bytes} {name : PAddr} {n : Nat}

theorem returned (args : Call r base out dst)
    (h : Name.Output (strRegs r v len x y) t (changed r st base dst v len x) st' base name n) :
    Returned r (restored t r base) := by
  refine ⟨rfl,args.sp.symm,h.gp,h.tp,rfl,rfl,rfl,?_⟩
  intro d lo hi
  have first := h.saved d (.inr (.inr ⟨by omega,hi⟩))
  refine Eq.trans (b := t.get d) ?_ (first.trans (strQuiet r v len x y lo))
  simp (disch := decide) only [restored, RegMap.get, quiet lo]

theorem outputFields (layout : Layout base out dst)
    (h : Name.Output (strRegs r v len x y) t (changed r st base dst v len x) st' base name n) :
    Values (packet st' out (t.get 10) (t.get 11) (t.get 18) (t.get 9)) out dst v len x name n := by
  have := layout.separate
  have := layout.beforeDst
  have payload : t.get 18 = v+12 := h.saved 18 (by decide)
  have bytes : t.get 9 = BitVec.setWidth 64 x.value := h.saved 9 (by decide)
  have a (k : Nat) (ha : base ≤ k) :
      read st' k 8 = read (changed r st base dst v len x) k 8 :=
    Allocation.read_ext _ _ _ _ fun j _ => h.kept (k+j) (by omega)
  constructor
  · simp (disch := omega) only [packet, read_other, a, changed, updatedStack, read_write]
  · simp (disch := omega) only [packet, read_other, a, changed, updatedStack, read_write]
  all_goals simp (disch := omega) only [packet, read_other, read_write, h.ptr, h.len, payload, bytes]

theorem spills (layout : Layout base out dst)
    (h : Name.Output (strRegs r v len x y) t (changed r st base dst v len x) st' base name n) :
    Spills r st' base := by
  have := layout.beforeDst
  have a (k : Nat) (ha : base ≤ k) :
      read st' k 8 = read (changed r st base dst v len x) k 8 :=
    Allocation.read_ext _ _ _ _ fun j _ => h.kept (k+j) (by omega)
  constructor <;> simp (disch := omega) only [a, changed, updatedStack, stack, read_other, read_write]

theorem kept (out : Nat)
    (h : Name.Output (strRegs r v len x y) t (changed r st base dst v len x) st' base name n) :
    Kept st (packet st' out (t.get 10) (t.get 11) (t.get 18) (t.get 9)) base out dst := by
  intro j surrounding buf slice
  rw [packet]
  iterate 4 rw [write, ite_eq_right (by omega)]
  rw [h.kept _ (by omega), changed, updatedStack, stack]
  iterate 6 rw [write, ite_eq_right (by omega)]
end

end M0.Runtime.Node.Property
