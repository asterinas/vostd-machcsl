import M0.Runtime.Allocation.DeviceCheck

/-! From the return of the device_type query through validation of the
"cpu" property, ending at the query of "reg". -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Device

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem run {size : Nat} {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (tr : Traversal b (Cpus.memory st m))
    (data : Found st 0x3ea8 a size) (val : AsStr.Value b.ram m a size 3) (nz : a ≠ 0)
    (cpu : ∀ st, Cpu b (Cpus.memory st m) a) (ro : ∀ st, Cpu b (Cpus.memory st m) key) :
    ∃ k t st', program.run b.ram ret (frame r st m) k = some (KA.cpuProperty,frame t st' m) ∧
      Live t i ∧ Query t sp Cell.ptr regName 3 Cell.startPC ∧
      Traversal b (Cpus.memory st' m) ∧ (∀ j, 0x3d20 ≤ j → st' j = st j) := by
  obtain ⟨left,live,args⟩ := found p h data m
  obtain ⟨k,u,st',stringOK,str⟩ := AsStr.run (Cpus.context p) args val
  have kept : ∀ j, 0x3d20 ≤ j → st' j = st j := fun j hj => str.kept j (Or.inr hj)
  have tr' := tr.stable kept
  obtain ⟨test,ok⟩ := check (live.string str) (by rw [str.ptr]; exact nz) str.len b.ram st' m
  obtain ⟨q,cmp,ok'⟩ := matchKey ok rfl rfl rfl
    (by rw [show (compare u).get 10 = a from str.ptr]; exact cpu st') (ro st')
  obtain ⟨last,post⟩ := reg p ok' tr'.reg
  exact ⟨_,_,st',transfer left (transfer stringOK (transfer test (transfer cmp
    (first (k := 0) last rfl)))),post.1,post.2,tr',kept⟩

end Device
end M0.Runtime.Allocation.Processors
