import M0.Runtime.Allocation.LookupGate
import M0.Runtime.Allocation.CountCompare

/-! Bytewise comparison of the linked property key with a nonempty
name in the FDT string table, for arbitrary equal key lengths. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

def Equal (b : BootConfig) (m : Memory) : PAddr → PAddr → Nat → Prop
  | _,_,0 => True
  | a,d,n+1 => (∃ x, Byte b m a x ∧ Byte b m d x) ∧ Equal b m (a+1) (d+1) n

def compare (u : RegMap) :=
  let t := ((u.set 10 (u.get 19)).set 11 (u.get 18)).set 12 (u.get 9)
  (t.set 1 (comparePC+6+0x4000)).set 1 matchPC

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

variable {u : RegMap} {b : BootConfig} {k : Nat} {p : PAddr}

theorem invokeCompare (bank : RamBank) (m : Memory) (h : Regs r u off) :
    program.step bank comparePC ⟨u,m⟩ = some (KA.memcmp,⟨compare u,m⟩) ∧
      Regs r (compare u) off ∧ (compare u).get 19 = u.get 19 := by
  have eq : program.step bank comparePC ⟨u,m⟩ =
      some (KA.memcmp,⟨compare u,m⟩) := by
    have e : program.step bank comparePC ⟨u,m⟩ =
        some (KA.memcmp,⟨((((u.set 10 (applyWord (· + ·) 0#64 (u.get 19))).set 11
          (applyWord (· + ·) 0#64 (u.get 18))).set 12 (applyWord (· + ·) 0#64 (u.get 9))).set 1
          (comparePC+6+0x4000)).set 1 matchPC,m⟩) := by kernel_rfl
    simp only [applyWord_eq,BitVec.zero_add] at e
    exact e
  exact ⟨eq,⟨h.sp,h.gp,h.tp,h.out,h.len,h.key,h.buf,h.four,h.nop,h.seven,h.prop,h.high⟩,rfl⟩

theorem positive (small : k+1 < 2^64) : Ascii.idx (k+1) ≠ 0 := by
  intro eq
  have he := congrArg BitVec.toNat eq
  rw [Ascii.idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at he
  change k+1 = 0 at he
  omega

theorem walk (h : Regs r u off) (link : u.get 1 = matchPC) (len : u.get 12 = Ascii.idx k)
    (small : k < 2^64) (bytes : Equal b m (u.get 10) (u.get 11) k) :
    ∃ v, program.run b.ram (Compare.nextPC (Ascii.idx k)) ⟨u,m⟩ (2*k+1) =
      some (matchPC,⟨v,m⟩) ∧ Regs r v off ∧ v.get 19 = u.get 19 ∧ v.get 10 = 0 := by
  induction k generalizing u with
  | zero =>
    have eq : program.step b.ram Compare.endPC ⟨u.set 1 matchPC,m⟩ =
        some (matchPC,⟨(u.set 1 matchPC).set 10 0,m⟩) := by kernel_rfl
    rw [set_known _ _ _ link] at eq
    exact ⟨_,first (k := 0) eq rfl,⟨h.sp,h.gp,h.tp,h.out,h.len,h.key,h.buf,h.four,h.nop,h.seven,h.prop,h.high⟩,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨⟨x,l,d⟩,tail⟩ := bytes
    have dec : u.get 12 + 0xffffffffffffffff = Ascii.idx k := by
      rw [len,Ascii.idx,BitVec.ofNat_add,BitVec.add_assoc]
      change BitVec.ofNat 64 k + 0#64 = _
      exact BitVec.add_zero _
    have step := Compare.step (r := u) l d dec
    have kept : Regs r (Compare.update u x (Ascii.idx k)) off :=
      ⟨h.sp,h.gp,h.tp,h.out,h.len,h.key,h.buf,h.four,h.nop,h.seven,h.prop,h.high⟩
    obtain ⟨v,last,post,key,zero⟩ := ih kept link rfl (by omega) tail
    rw [Compare.nextPC,ite_eq_left (bne_iff_ne.mpr (positive small)),
      show 2*k.succ+1 = 2+(2*k+1) by omega]
    exact ⟨v,transfer step last,post,key,zero⟩

theorem matchName (h : Regs r u off) (len : r.get 13 = Ascii.idx k) (small : k < 2^64)
    (nz : 0 < k) (bytes : Equal b m (u.get 19) (r.get 12) k) :
    ∃ v, program.run b.ram comparePC ⟨u,m⟩ (2*k+1+3) = some (copyPC,⟨v,m⟩) ∧
      Regs r v off ∧ v.get 19 = u.get 19 := by
  obtain ⟨call,regs,_⟩ := invokeCompare b.ram m h
  have n : (compare u).get 12 = Ascii.idx k := h.len.trans len
  have bytes' : Equal b m ((compare u).get 10) ((compare u).get 11) k := by
    change Equal b m (u.get 19) (u.get 18) k
    rwa [h.key]
  obtain ⟨v,run,post,unchanged,zero⟩ := walk regs rfl n small bytes'
  have neq : Ascii.idx k ≠ 0 := by cases k with
    | zero => omega
    | succ => exact positive small
  rw [Compare.nextPC,ite_eq_left (bne_iff_ne.mpr neq)] at run
  have test : bcond .BEQ ((compare u).get 12) ((compare u).get 0) = false :=
    beq_eq_false_iff_ne.mpr (show (compare u).get 12 ≠ 0 from n ▸ neq)
  have head : program.step b.ram KA.memcmp ⟨compare u,m⟩ = some (Compare.pc,⟨compare u,m⟩) := by
    have eq : program.step b.ram KA.memcmp ⟨compare u,m⟩ =
        (Act.run KA.memcmp Compare.pc ⟨compare u,m⟩
          (.core (.simple (.branch .BEQ 12 0 22))) b.ram).bind (suffixRun Blocks.b677 1 b.ram) := by
      kernel_rfl
    rw [eq,Allocation.branch (pc := KA.memcmp) (k := 22) test]
    rfl
  have last : program.step b.ram matchPC ⟨v.set 10 0,m⟩ =
      some (copyPC,⟨(v.set 10 0).set 10 0,m⟩) := by kernel_rfl
  rw [set_known _ _ _ zero,set_known _ _ _ zero] at last
  exact ⟨v,first call (first head (transfer run (first (k := 0) last rfl))),post,unchanged⟩

end M0.Runtime.Allocation.Processors.Lookup
