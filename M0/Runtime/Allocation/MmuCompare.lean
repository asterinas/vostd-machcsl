import M0.Runtime.Allocation.Status

/-! For "riscv,svXX", memcmp agrees with "riscv,none" on the first
six bytes. It returns immediately after comparing s with n. The
checked mismatch therefore does not depend on the page table mode. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Usable

def diffPC := KA.memcmp + 0x1a
def diffRet := KA.usableHarts + 0xd0
def noneKey := KA.usableHarts+0xbe+0x1f000-0x73c

def Diff (b : BootConfig) (m : Memory) : PAddr → PAddr → Nat → Prop
  | a,d,0 => Byte b m a 115 ∧ Byte b m d 110
  | a,d,n+1 => (∃ x, Byte b m a x ∧ Byte b m d x) ∧ Diff b m (a+1) (d+1) n

def different (r : RegMap) := ((r.set 13 115).set 14 110).set 10 5

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem mismatch (h : Saved b r st m i) (link : r.get 1 = diffRet)
    (l : Byte b (Cpus.memory st m) (r.get 10) 115)
    (k : Byte b (Cpus.memory st m) (r.get 11) 110) :
    program.run b.ram Compare.pc (frame r st m) 2 = some (diffRet,frame (different r) st m) ∧
      Saved b (different r) st m i := by
  have head : program.run b.ram Compare.pc (frame r st m) 1 =
      some (diffPC,frame ((r.set 13 115).set 14 110) st m) := by
    have e₁ : effective r 10 0 = r.get 10 := BitVec.add_zero _
    have e₂ : effective (r.set 13 115) 11 0 = r.get 11 := BitVec.add_zero _
    have x : ByteAt b.ram st m (r.get 10) 115 := ⟨l.legal,l.read⟩
    have y : ByteAt b.ram st m (r.get 11) 110 := ⟨k.legal,k.read⟩
    rw [one Blocks.b678]
    simp only [sites,Blocks.b678,basic,Option.getD_some]
    rw [byteLoad false 13 10 0 (Compare.pc+4) x e₁]
    change Early.run _ (frame (r.set 13 115) st m) _ _ = _
    rw [byteLoad false 14 11 0 (Compare.pc+8) y e₂]
    rfl
  have tail : program.run b.ram diffPC (frame (((r.set 1 diffRet).set 13 115).set 14 110) st m) 1 =
      some (diffRet,frame (different (r.set 1 diffRet)) st m) := by kernel_rfl
  rw [set_known _ _ _ link] at tail
  exact ⟨transfer head tail,h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩

theorem shared {n : Nat} (h : Saved b r st m i) (link : r.get 1 = diffRet)
    (len : r.get 12 = Ascii.idx (n+4)) (small : n+4 < 2^64)
    (data : Diff b (Cpus.memory st m) (r.get 10) (r.get 11) n) :
    ∃ q, program.run b.ram Compare.pc (frame r st m) (2*n+2) = some (diffRet,frame q st m) ∧
      Saved b q st m i ∧ q.get 10 = 5 := by
  induction n generalizing r with
  | zero =>
    obtain ⟨l,k⟩ := data
    obtain ⟨run,ok⟩ := mismatch h link l k
    exact ⟨_,run,ok,rfl⟩
  | succ n ih =>
    obtain ⟨⟨x,l,k⟩,rest⟩ := data
    let z := Ascii.idx (n+4)
    have dec : r.get 12 + 0xffffffffffffffff = z := by
      rw [len,show n.succ+4 = (n+4)+1 by omega,Ascii.idx,BitVec.ofNat_add,BitVec.add_assoc]
      change BitVec.ofNat 64 (n+4) + 0#64 = z
      exact BitVec.add_zero _
    have nz : z ≠ 0 := by
      intro e
      have bad := congrArg BitVec.toNat e
      unfold z at bad
      rw [Ascii.idx,BitVec.toNat_ofNat] at bad
      change (n+4) % 2^64 = 0 at bad
      omega
    have step := Compare.step (r := r) l k dec
    rw [Compare.nextPC,ite_eq_left (bne_iff_ne.mpr nz)] at step
    have saved : Saved b (Compare.update r x z) st m i :=
      ⟨h.stack,h.node,h.link,
        ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
          h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩
    obtain ⟨q,end',post⟩ := ih saved link rfl (by omega) rest
    rw [show 2*n.succ+2 = 2+(2*n+2) by omega]
    exact ⟨q,transfer step end',post⟩

theorem diff (h : Saved b r st m i) (link : r.get 1 = diffRet)
    (len : r.get 12 = 10) (data : Diff b (Cpus.memory st m) (r.get 10) (r.get 11) 6) :
    ∃ q, program.run b.ram KA.memcmp (frame r st m) 15 = some (diffRet,frame q st m) ∧
      Saved b q st m i ∧ q.get 10 = 5 := by
  have start : program.step b.ram KA.memcmp (frame (r.set 12 10) st m) =
      some (Compare.pc,frame (r.set 12 10) st m) := by kernel_rfl
  rw [set_known _ _ _ len] at start
  obtain ⟨q,run,post⟩ := shared h link len (by decide +kernel) data
  exact ⟨q,first start run,post⟩

end Usable
end M0.Runtime.Allocation.Processors
