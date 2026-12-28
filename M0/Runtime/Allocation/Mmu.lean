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
  (q.set 1 (mmuRet+6+0x14000)).set 1 mmuDone

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem foundMmu {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i) (data : Found st 0x3cf0 a 11) :
    program.run b.ram mmuRet (frame r st m) 2 = some (KA.nodeString,frame (mmuString r st) st m) ∧
      Saved b (mmuString r st) st m i ∧ AsStr.Args (mmuString r st) st 0x3cd0 0x3cf0 a 11 := by
  let u := r.set 10 (read st 0x3cf0 8)
  have head : program.run b.ram mmuRet (frame r st m) 1 = some (mmuRet+4,frame u st m) := by
    have cond : bcond .BEQ (u.get 10) (u.get 0) = false := beq_eq_false_iff_ne.mpr data.name
    change program.run (Cpus.context p).bank _ _ _ = _
    rw [one Blocks.b113]
    simp only [sites,Blocks.b113,basic,Option.getD_some]
    rw [Ascii.restore (Cpus.context p) 10 0x3cf0 0 (mmuRet+2) (read st 0x3cf0 8) h.stack
      (by decide) (by decide +kernel) rfl]
    change Early.run _ (frame u st m) _ _ = _
    rw [Node.branch .BEQ 10 0 0x1fae false (mmuRet+4) cond]
    rfl
  have tail : program.run b.ram (mmuRet+4) (frame u st m) 1 =
      some (KA.nodeString,frame (mmuString r st) st m) := by
    have e : program.run b.ram (mmuRet+4) (frame ((r.set 2 localSP).set 10 (read st 0x3cf0 8)) st m) 1 =
        some (KA.nodeString,frame (mmuString (r.set 2 localSP) st) st m) := by kernel_rfl
    rw [set_known _ _ _ h.stack] at e
    exact e
  refine ⟨transfer head tail,⟨h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩,h.stack,rfl,?_,?_,?_,?_,?_,?_,data.ptr,data.size⟩
  all_goals first | change mmuDone.toNat % 2 = 0; decide +kernel | decide +kernel

theorem mmu {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i) (data : Found st 0x3cf0 a 11)
    (val : AsStr.Value b.ram m a 9) (nz : a ≠ 0)
    (cmp : ∀ st, Diff b (Cpus.memory st m) a noneKey 6) :
    ∃ k t st', program.run b.ram mmuRet (frame r st m) k = some (KA.cpuProperty,frame t st' m) ∧
      Live t i ∧ Query t sp Device.slot device 11 Device.ret ∧ Traversal b (Cpus.memory st' m) ∧
      (∀ j, 0x3cf0 ≤ j → st' j = st j) := by
  obtain ⟨left,live,args⟩ := foundMmu p h data
  obtain ⟨k,u,st',str,post⟩ := AsStr.run (Cpus.context p) args val
  have held := live.string post
  obtain ⟨q,right,out⟩ := nextQuery p held (by rw [post.ptr]; exact nz) post.len
    (by rw [post.ptr]; exact cmp st')
  exact ⟨_,_,st',transfer left (transfer str right),out.1,out.2,held.data,
    fun j hj => post.kept j (Or.inr hj)⟩

end Usable
end M0.Runtime.Allocation.Processors
