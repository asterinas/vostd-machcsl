import M0.Code.Advance
import M0.Runtime.Allocation.CountCell
import M0.Runtime.Allocation.StringRun

/-! Traversal invariants around calls that return a property on the
stack. Above count_processors' SP the iterator state is live, including
the pointer to the constant "reg". -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

structure Found (st : Bytes) (off : Nat) (a : PAddr) (n : Nat) : Prop where
  name : read st off 8 ≠ 0
  ptr : read st (off+16) 8 = a
  size : read st (off+24) 8 = Ascii.idx n

structure Query (r : RegMap) (stack out key len ret : PAddr) : Prop where
  sp : r.get 2 = stack
  dst : r.get 10 = out
  ptr : r.get 11 = Pack.ptr
  key : r.get 12 = key
  len : r.get 13 = len
  ra : r.get 1 = ret

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem Traversal.stable {st' : Bytes} (h : Traversal b (Cpus.memory st m))
    (keep : ∀ j, 0x3d20 ≤ j → st' j = st j) : Traversal b (Cpus.memory st' m) := by
  have shape : (Cpus.memory st' m).map View.area = (Cpus.memory st m).map View.area := rfl
  refine ⟨h.toHeld.keep shape ?_,h.work.transport shape,Cpus.protect keep h.reg (by decide +kernel)⟩
  intro a n v w ha
  exact Cpus.protect keep w (Nat.le_trans (by decide +kernel) ha)

theorem Live.string {u : RegMap} {st' : Bytes} {k : Nat} (h : Live r i)
    (post : Node.Name.Output r u st st' 0x3d20 a k) : Live u i :=
  ⟨post.stack,post.gp.trans h.gp,
    (congrArg (BitVec.extractLsb' 0 32) (post.saved 8 (by decide))).trans h.count,
    (post.saved 9 (by decide)).trans h.cpu,(post.saved 18 (by decide)).trans h.type,
    (post.saved 21 (by decide)).trans h.fromPtr,(post.saved 22 (by decide)).trans h.toPtr,
    (post.saved 23 (by decide)).trans h.threshold,(post.saved 24 (by decide)).trans h.marker,
    (post.saved 25 (by decide)).trans h.three⟩

namespace Device

def slot := sp+0x188
def ret := rv_pc% KA.processorCount [136]
def after := rv_pc% KA.processorCount [141]
def call (r : RegMap) :=
  let q := (((r.set 10 slot).set 11 Pack.ptr).set 13 11).set 12 device
  (q.set 1 (PcRel.upper (rv_pc% KA.processorCount [134]) KA.cpuProperty)).set 1 ret

theorem enter (h : Live r i) (ok : r.get 10 = 1) (bank : RamBank) (m : Memory) :
    program.run bank Pack.ret ⟨r,m⟩ 2 = some (KA.cpuProperty,⟨call r,m⟩) ∧
      Live (call r) i ∧ Query (call r) sp slot device 11 ret := by
  let q := ((r.set 2 sp).set 10 1).set 18 device
  have e : program.run bank Pack.ret ⟨q,m⟩ 2 = some (KA.cpuProperty,⟨call q,m⟩) := by
    unfold q
    kernel_rfl
  unfold q at e
  rw [set_known _ _ _ h.stack,set_known _ _ _ ok,set_known _ _ _ h.type] at e
  exact ⟨e,⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩,
    h.stack,rfl,rfl,rfl,rfl,rfl⟩

def string (r : RegMap) (st : Bytes) :=
  let q := (r.set 10 (read st 0x3ea8 8)).set 10 slot
  (q.set 1 (PcRel.upper (rv_next% ret [3]) KA.nodeString)).set 1 after

theorem found {size : Nat} {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (data : Found st 0x3ea8 a size) (m : Memory) :
    program.run b.ram ret (frame r st m) 2 = some (KA.nodeString,frame (string r st) st m) ∧
      Live (string r st) i ∧ AsStr.Args (string r st) st 0x3d00 0x3ea8 a size := by
  let u := r.set 10 (read st 0x3ea8 8)
  have head : program.run b.ram ret (frame r st m) 1 = some ((rv_next% ret [2]),frame u st m) := by
    have cond : bcond .BEQ (u.get 10) (u.get 0) = false := beq_eq_false_iff_ne.mpr data.name
    change program.run (Cpus.context p).bank _ _ _ = _
    rw [one Blocks.processorCount_at136]
    simp only [sites,Blocks.processorCount_at136,basic,Option.getD_some]
    rw [Ascii.restore (Cpus.context p) 10 0x3d20 0x188 (rv_next% ret [1]) (read st 0x3ea8 8) h.stack
      (by decide) (by decide +kernel) rfl]
    change Early.run _ (frame u st m) _ _ = _
    rw [Node.branch .BEQ 10 0 0x1efc false (rv_next% ret [2]) cond]
    rfl
  have tail : program.run b.ram (rv_next% ret [2]) (frame u st m) 1 =
      some (KA.nodeString,frame (string r st) st m) := by
    have e : program.run b.ram (rv_next% ret [2]) (frame ((r.set 2 sp).set 10 (read st 0x3ea8 8)) st m) 1 =
        some (KA.nodeString,frame (string (r.set 2 sp) st) st m) := by kernel_rfl
    rw [set_known _ _ _ h.stack] at e
    exact e
  refine ⟨transfer head tail,⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩,
    h.stack,rfl,?_,?_,?_,?_,?_,?_,data.ptr,data.size⟩
  change (0x3d00 : Nat) % 8 = 0
  all_goals first | change after.toNat % 2 = 0; decide +kernel | decide +kernel

end Device
end M0.Runtime.Allocation.Processors
