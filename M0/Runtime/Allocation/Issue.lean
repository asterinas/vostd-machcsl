import M0.Runtime.Allocation.ReturnHigh
import M0.Runtime.Pools.Cursors

/-! Machine-code refinement of the two-cursor allocator. The same
entry handles the AP fast path, high allocations, a partially used
high pool and failure. A rejected request is an ordinary return. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions.Normalize
open Pools Fallback

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable {b : BootConfig} {m : Memory} {r : RegMap} {lo hi n : PAddr} {f : CallFrame}

def Reply (r t : RegMap) : Option PAddr → Prop
  | some a => Returns r t a
  | none => t.get 1 = r.get 1 ∧ t.get 2 = r.get 2 ∧ t.get 3 = r.get 3 ∧
      (∀ i : Reg, i.toNat = 8 ∨ i.toNat = 9 ∨ 18 ≤ i.toNat → t.get i = r.get i) ∧
      t.get 10 = 0

/-- The only allocator writes are the AMO and release on the flag
and, on success, one cursor update. The return PC is saved on the stack. -/
def WritesFor (m out : Memory) (ra lo hi n : PAddr) (answer : Option PAddr)
    (f : CallFrame := apFrame) : Prop := match answer with
  | none => out = failedMem f m ra
  | some a => (a = lo ∧ out = returned m ra (lo+n) f) ∨
              (a = hi ∧ out = highMem f m ra (hi+n))

def Call (b : BootConfig) (r : RegMap) (m : Memory) (lo hi n : PAddr)
    (result : Option PAddr × Cursors) (f : CallFrame := apFrame) : Prop :=
  ∃ (k : Nat) (t : State), 13 ≤ k ∧ k ≤ 16 ∧
    program.run b.ram KA.earlyAlloc ⟨r,m⟩ k = some (jumpPc (r.get 1),t) ∧
    Reply r t.regs result.1 ∧ WritesFor m t.mem (r.get 1) lo hi n result.1 f ∧
    Fields b t.mem result.2.low.tail 0 result.2.high.tail f

private theorem highSaved (r : RegMap) (b : BootConfig) (n lo hi : PAddr)
    (i : Reg) (hx : i.toNat = 8 ∨ i.toNat = 9 ∨ 18 ≤ i.toNat) :
    (restoreRegs f (success r n lo hi b) (r.get 1)).get i = r.get i ∧
    (restoreRegs f (endRegs r n lo hi b) (r.get 1)).get i = r.get i := by
  have diff (k : Reg) (hk : k.toNat < 8 ∨ (10 ≤ k.toNat ∧ k.toNat < 18)) : i ≠ k := by
    intro eq
    rw [eq] at hx
    omega
  simp only [restoreRegs, success, chooseRegs, endRegs, baseRegs, limitRegs, sumRegs, plusRegs,
    tailRegs, maskRegs, alignRegs, sizeRegs, activeRegs, entered, args, RegMap.get, RegMap.set]
  constructor <;> repeat' rw [ite_eq_right (diff _ (by decide +kernel))]

private theorem failReply (sp : r.get 2 = f.sp) :
    Reply r (restoreRegs f (endRegs r n lo hi b) (r.get 1)) none :=
  ⟨rfl,sp.symm,rfl,fun i hx => (highSaved r b n lo hi i hx).2,rfl⟩

private theorem highReply (sp : r.get 2 = f.sp) :
    Returns r (restoreRegs f (success r n lo hi b) (r.get 1)) hi :=
  ⟨rfl,sp.symm,rfl,fun i hx => (highSaved r b n lo hi i hx).1,rfl,rfl⟩

private theorem checkedAdd (a n : PAddr) :
    (a+n).ult a = decide (2^64 ≤ a.toNat + n.toNat) := by
  rw [BitVec.ult,BitVec.toNat_add]
  have := a.isLt
  have := n.isLt
  exact decide_eq_decide.mpr (by omega)

/-- No result or branch is a hypothesis. The low addition fits in
a machine word (in particular for a 4 GiB low pool and a Rust layout).
A carry out of the high addition is explicitly handled as failure. -/
theorem allocateAtFrame (p : imageBank.Within b.ram) (low : 4096 ≤ lo.toNat)
    (req : PageArgs lo n) (page : hi.toNat % 4096 = 0)
    (h : Fields b m lo 0 hi f) (sp : r.get 2 = f.sp)
    (align : r.get 10 = 4096) (amount : r.get 11 = n) :
    Call b r m lo hi n ((Cursors.ofTails b lo hi).step n.toNat) f := by
  let s := Cursors.ofTails b lo hi
  by_cases fit : lo.toNat + n.toNat ≤ (lowEnd (layoutFor b)).toNat
  · have old : Request b lo n := ⟨low,req.aligned,req.positive,req.pages,fit⟩
    obtain ⟨run,ret,fields⟩ := allocateLow p old h sp align amount
    rw [Cursors.stepLow (s := s) (n := n.toNat) fit]
    refine ⟨13,_,by decide,by decide,run,ret,Or.inl ⟨rfl,rfl⟩,?_⟩
    simpa only [s,Cursors.ofTails,Allocator.Cursor.advance,show BitVec.ofNat 64 n.toNat = n from BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt n.isLt)] using fields
  have short := Nat.lt_of_not_le fit
  have start := enter p req short h sp align amount
  have acq : Fields b (locked m (r.get 1) f) lo 1 hi f := (h.save (r.get 1)).acquire
  have read := readHigh (r := r) (n := n) p acq page
  have add := addHigh (b := b) (r := r) (n := n) (lo := lo)
    (m := locked m (r.get 1) f) page
  have unchanged : Fields b (failedMem f m (r.get 1)) lo 0 hi f := acq.unlock
  rw [checkedAdd] at add
  by_cases carry : 2^64 ≤ hi.toNat + n.toNat
  · have no := Nat.lt_of_lt_of_le (highEnd (layoutFor b)).isLt carry
    rw [Cursors.stepFail (s := s) (n := n.toNat) short no]
    rw [ite_eq_left (decide_eq_true carry)] at add
    have run := transfer start (first read (first add (first (k := 0) (failed (n := n) (r := r) p h sp) rfl)))
    exact ⟨14,_,by decide,by decide,run,failReply sp,rfl,unchanged⟩
  rw [ite_eq_right (by simp [carry])] at add
  have cmp := compareHigh (b := b) (r := r) (n := n) (lo := lo)
    (hi := hi) (m := locked m (r.get 1) f)
  rw [BitVec.ult,BitVec.toNat_add,Nat.mod_eq_of_lt (Nat.lt_of_not_le carry)] at cmp
  by_cases overflow : (highEnd (layoutFor b)).toNat < hi.toNat + n.toNat
  · rw [Cursors.stepFail (s := s) (n := n.toNat) short overflow]
    rw [ite_eq_left (decide_eq_true overflow)] at cmp
    have run := transfer start (first read (first add (first cmp
      (first (k := 0) (failed (n := n) (r := r) p h sp) rfl))))
    exact ⟨15,_,by decide,by decide,run,failReply sp,rfl,unchanged⟩
  rw [Cursors.stepHigh (s := s) (n := n.toNat) short (Nat.le_of_not_lt overflow)]
  rw [ite_eq_right (by simp [overflow])] at cmp
  have run := transfer start (first read (first add (first cmp (first chooseHigh
    (first (k := 0) (commitHigh (n := n) (r := r) p h sp) rfl)))))
  refine ⟨16,_,by decide,by decide,run,highReply sp,Or.inr ⟨rfl,rfl⟩,?_⟩
  have fields : Fields b (highMem f m (r.get 1) (hi+n)) lo 0 (hi+n) f :=
    (acq.commitHigh (hi+n)).unlock
  simpa only [s,Cursors.ofTails,Allocator.Cursor.advance,show BitVec.ofNat 64 n.toNat = n from BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt n.isLt)] using fields

theorem allocatePages (p : imageBank.Within b.ram) (low : 4096 ≤ lo.toNat)
    (req : PageArgs lo n) (page : hi.toNat % 4096 = 0)
    (h : Fields b m lo 0 hi) (sp : r.get 2 = callerSP)
    (align : r.get 10 = 4096) (amount : r.get 11 = n) :
    Call b r m lo hi n ((Cursors.ofTails b lo hi).step n.toNat) :=
  allocateAtFrame (f := apFrame) p low req page h sp align amount

end M0.Runtime.Allocation
