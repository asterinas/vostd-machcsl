import M0.Runtime.Allocation.StatusCheck

/-! Parse a present status property. The name pointer is tested for
presence before dereferencing its value as a string. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Usable

def string (r : RegMap) (st : Bytes) :=
  let q := (r.set 10 (read st 0x3cf0 8)).set 10 localSP
  (q.set 1 (statusRet+6+0x14000)).set 1 statusDone

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem found {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i) (data : Found st 0x3cf0 a 5) :
    program.run b.ram statusRet (frame r st m) 2 = some (KA.nodeString,frame (string r st) st m) ∧
      Saved b (string r st) st m i ∧ AsStr.Args (string r st) st 0x3cd0 0x3cf0 a 5 := by
  let u := r.set 10 (read st 0x3cf0 8)
  have head : program.run b.ram statusRet (frame r st m) 1 = some (statusRet+4,frame u st m) := by
    have cond : bcond .BEQ (u.get 10) (u.get 0) = false := beq_eq_false_iff_ne.mpr data.name
    change program.run (Cpus.context p).bank _ _ _ = _
    rw [one Blocks.b106]
    simp only [sites,Blocks.b106,basic,Option.getD_some]
    rw [Ascii.restore (Cpus.context p) 10 0x3cf0 0 (statusRet+2) (read st 0x3cf0 8) h.stack
      (by decide) (by decide +kernel) rfl]
    change Early.run _ (frame u st m) _ _ = _
    rw [Node.branch .BEQ 10 0 0x6c false (statusRet+4) cond]
    rfl
  have tail : program.run b.ram (statusRet+4) (frame u st m) 1 =
      some (KA.nodeString,frame (string r st) st m) := by
    have e : program.run b.ram (statusRet+4) (frame ((r.set 2 localSP).set 10 (read st 0x3cf0 8)) st m) 1 =
        some (KA.nodeString,frame (string (r.set 2 localSP) st) st m) := by kernel_rfl
    rw [set_known _ _ _ h.stack] at e
    exact e
  refine ⟨transfer head tail,⟨h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩,h.stack,rfl,?_,?_,?_,?_,?_,?_,data.ptr,data.size⟩
  all_goals first | change statusDone.toNat % 2 = 0; decide +kernel | decide +kernel

theorem length (h : Saved b r st m i) (nz : r.get 10 ≠ 0) (len : r.get 11 = 4) :
    program.run b.ram statusDone (frame r st m) 2 = some (comparePC,frame (r.set 12 4) st m) ∧
      Saved b (r.set 12 4) st m i := by
  have head : program.run b.ram statusDone (frame r st m) 1 =
      some (statusDone+2,frame r st m) := by
    have cond : bcond .BEQ (r.get 10) (r.get 0) = false := beq_eq_false_iff_ne.mpr nz
    rw [one Blocks.b108]
    simp only [sites,Blocks.b108,basic,Option.getD_some]
    rw [Node.branch .BEQ 10 0 0x24 false (statusDone+2) cond]
    rfl
  have tail : program.run b.ram (statusDone+2) (frame (r.set 11 4) st m) 1 =
      some (comparePC,frame ((r.set 11 4).set 12 4) st m) := by kernel_rfl
  rw [set_known _ _ _ len] at tail
  exact ⟨transfer head tail,h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩

theorem statusOkay {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i) (data : Found st 0x3cf0 a 5)
    (val : AsStr.Value b.ram m a 3) (nz : a ≠ 0) (ok : Okay b.ram m a) :
    ∃ k t st', program.run b.ram statusRet (frame r st m) k = some (KA.cpuProperty,frame t st' m) ∧
      Saved b t st' m i ∧ Query t localSP localSP mmuKey 8 mmuRet ∧
      (∀ j, 0x3cf0 ≤ j → st' j = st j) := by
  obtain ⟨left,live,args⟩ := found p h data
  obtain ⟨k,u,st',str,post⟩ := AsStr.run (Cpus.context p) args val
  obtain ⟨test,valid⟩ := length (live.string post) (by rw [post.ptr]; exact nz) post.len
  obtain ⟨cmp,next'⟩ := compare valid post.ptr ok
  obtain ⟨last,final⟩ := query next'
  exact ⟨_,_,st',transfer left (transfer str (transfer test (transfer cmp last))),
    final.1,final.2,fun j hj => post.kept j (Or.inr hj)⟩

end Usable
end M0.Runtime.Allocation.Processors
