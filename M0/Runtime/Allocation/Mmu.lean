import M0.Code.Advance
import M0.Runtime.Allocation.MmuDone

/-! Read the MMU property of a usable hart and return to the kernel
routine that inspects device_type. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Usable

def mmuString (r : RegMap) (st : Bytes) :=
  let q := (r.set 10 (read st 0x3cf0 8)).set 10 localSP
  (q.set 1 (PcRel.upper (rv_next% mmuRet [3]) KA.nodeString)).set 1 mmuDone

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem mmuName {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i)
    (missing : Bool) (test : bcond .BEQ (read st 0x3cf0 8) 0 = missing) :
    let u := r.set 10 (read st 0x3cf0 8)
    program.run b.ram mmuRet (frame r st m) 1 =
      some ((if missing then (rv_next% shortRejectPC [1]) else (rv_next% mmuRet [2])),frame u st m) := by
  let u := r.set 10 (read st 0x3cf0 8)
  change bcond .BEQ (u.get 10) (u.get 0) = missing at test
  change program.run (Cpus.context p).bank _ _ _ = _
  rw [one Blocks.usableHarts_at58]
  simp only [sites,Blocks.usableHarts_at58,basic,Option.getD_some]
  rw [Ascii.restore (Cpus.context p) 10 0x3cf0 0 (rv_next% mmuRet [1]) (read st 0x3cf0 8) h.stack
    (by decide) (by decide +kernel) rfl]
  change Early.run _ (frame u st m) _ _ = _
  cases missing
  · rw [Node.branch .BEQ 10 0 0x1fae false (rv_next% mmuRet [2]) test]; rfl
  rw [Node.branch .BEQ 10 0 0x1fae true (rv_next% shortRejectPC [1]) test]
  rfl

theorem noMmu {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i)
    (missing : read st 0x3cf0 8 = 0) :
    ∃ t, program.run b.ram mmuRet (frame r st m) 2 = some (Pack.ret,frame t st m) ∧
      Live t i ∧ t.get 10 = 0 := by
  have head := mmuName p h true (beq_iff_eq.mpr missing)
  dsimp only at head
  rw [missing] at head
  exact ⟨_,transfer head (popZero p h),liveBack _ _ h.live,rfl⟩

theorem foundMmu {n : Nat} {allowHigh : Bool} (p : Plan b allowHigh)
    (h : Saved b r st m i) (data : Found st 0x3cf0 a n) :
    program.run b.ram mmuRet (frame r st m) 2 = some (KA.nodeString,frame (mmuString r st) st m) ∧
      Saved b (mmuString r st) st m i ∧ AsStr.Args (mmuString r st) st 0x3cd0 0x3cf0 a n := by
  let u := r.set 10 (read st 0x3cf0 8)
  have head := mmuName p h false (beq_eq_false_iff_ne.mpr data.name)
  have tail : program.run b.ram (rv_next% mmuRet [2]) (frame u st m) 1 =
      some (KA.nodeString,frame (mmuString r st) st m) := by
    have e : program.run b.ram (rv_next% mmuRet [2]) (frame ((r.set 2 localSP).set 10 (read st 0x3cf0 8)) st m) 1 =
        some (KA.nodeString,frame (mmuString (r.set 2 localSP) st) st m) := by kernel_rfl
    rw [set_known _ _ _ h.stack] at e
    exact e
  refine ⟨transfer head tail,⟨h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩,h.stack,rfl,?_,?_,?_,?_,?_,?_,data.ptr,data.size⟩
  all_goals first | change mmuDone.toNat % 2 = 0; decide +kernel | decide +kernel

theorem mmu {n size : Nat} {allowHigh enabled : Bool} (p : Plan b allowHigh) (h : Saved b r st m i)
    (data : Found st 0x3cf0 a size) (val : AsStr.Value b.ram m a size n)
    (nz : a ≠ 0) (mode : Mode b m a n enabled) :
    ∃ k t st', program.run b.ram mmuRet (frame r st m) k = some (Pack.ret,frame t st' m) ∧
      Live t i ∧ t.get 10 = decision enabled ∧ Traversal b (Cpus.memory st' m) ∧
      (∀ j, 0x3cf0 ≤ j → st' j = st j) := by
  obtain ⟨left,live,args⟩ := foundMmu p h data
  obtain ⟨k,u,st',str,post⟩ := AsStr.run (Cpus.context p) args val
  have held := live.string post
  obtain ⟨_,q,right,out⟩ := Mode.run p held post.ptr nz post.len mode
  exact ⟨_,q,st',transfer left (transfer str right),out.1,out.2,held.data,
    fun j hj => post.kept j (Or.inr hj)⟩

end Usable
end M0.Runtime.Allocation.Processors
