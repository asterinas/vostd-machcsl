import M0.Runtime.Allocation.Device

/-! is_usable_hart saves the count and return address immediately
below count_processors' stack pointer. The status and mmu-type calls
reuse the 32-byte property record below those slots. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 1000000
set_option maxRecDepth 32768

namespace Usable

def localSP := Node.Stack.addr 0x3cf0
def statusKey := HartKeys.status.value
def statusRet := rv_pc% KA.usableHarts [11]
def mmuPC := rv_pc% KA.usableHarts [51]
def mmuKey := HartKeys.mmuType.value
def mmuRet := rv_pc% KA.usableHarts [58]

def resume (r : RegMap) (st : Bytes) := (r.set 2 sp).set 8 (read st 0x3d10 8)

structure Saved (b : BootConfig) (r : RegMap) (st : Bytes) (m : Memory) (i : Nat) : Prop where
  stack : r.get 2 = localSP
  node : r.get 8 = Pack.ptr
  link : read st 0x3d18 8 = Pack.ret
  live : Live (resume r st) i
  data : Traversal b (Cpus.memory st m)

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem Saved.keep {u : RegMap} {st' : Bytes} (h : Saved b r st m i)
    (stack : u.get 2 = localSP) (gp : u.get 3 = r.get 3)
    (pres : ∀ d : Reg, d = 8 ∨ d = 9 ∨ (18 ≤ d.toNat ∧ d.toNat ≤ 27) → u.get d = r.get d)
    (keep : ∀ j, 0x3d10 ≤ j → st' j = st j) : Saved b u st' m i := by
  have eq (k : Nat) (lo : 0x3d10 ≤ k) : read st' k 8 = read st k 8 :=
    Allocation.read_ext _ _ _ _ (fun j _ => keep _ (by omega))
  refine ⟨stack,(pres 8 (by decide)).trans h.node,(eq _ (by decide)).trans h.link,
    ⟨rfl,gp.trans h.live.gp,?_,
      (pres 9 (by decide)).trans h.live.cpu,(pres 18 (by decide)).trans h.live.type,
      (pres 21 (by decide)).trans h.live.fromPtr,(pres 22 (by decide)).trans h.live.toPtr,
      (pres 23 (by decide)).trans h.live.threshold,(pres 24 (by decide)).trans h.live.marker,
      (pres 25 (by decide)).trans h.live.three⟩,h.data.stable (fun j hj => keep j (by omega))⟩
  exact (congrArg (BitVec.extractLsb' 0 32) (eq 0x3d10 (by decide))).trans h.live.count

theorem Saved.string {u : RegMap} {st' : Bytes} {n : Nat} (h : Saved b r st m i)
    (post : Node.Name.Output r u st st' 0x3cf0 a n) : Saved b u st' m i :=
  h.keep post.stack post.gp post.saved (fun j hj => post.kept j (Or.inr (by omega)))

def spilled (r : RegMap) (st : Bytes) :=
  write (write st 0x3d18 8 Pack.ret) 0x3d10 8 (r.get 8)

def status (r : RegMap) :=
  let s := ((r.set 2 localSP).set 8 Pack.ptr).set 12 HartKeys.status.upper
  let s := (((s.set 12 statusKey).set 10 localSP).set 13 6).set 11 Pack.ptr
  (s.set 1 (PcRel.upper (rv_pc% KA.usableHarts [9]) KA.cpuProperty)).set 1 statusRet

def incoming (r : RegMap) := ((r.set 2 sp).set 10 Pack.ptr).set 1 Pack.ret

theorem enterRaw (c : Context) (r : RegMap) (st : Bytes) (m : Memory) :
    program.run c.bank KA.usableHarts (frame (incoming r) st m) 1 =
      some (KA.cpuProperty,frame (status (incoming r)) (spilled r st) m) := by
  rw [one Blocks.usableHarts_at0]
  simp only [sites,Blocks.usableHarts_at0,basic,Option.getD_some]
  rw [core (rv_pc% KA.usableHarts [1]) 2 localSP,
    Ascii.save c 2 1 0x3cf0 0x28 (rv_pc% KA.usableHarts [2]) (by rfl) (by decide) (by decide +kernel),
    Ascii.save c 2 8 0x3cf0 0x20 (rv_pc% KA.usableHarts [3]) (by rfl) (by decide) (by decide +kernel)]
  kernel_rfl

theorem enter {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (data : Traversal b (Cpus.memory st m))
    (arg : r.get 10 = Pack.ptr) (ra : r.get 1 = Pack.ret) :
    program.run b.ram KA.usableHarts (frame r st m) 1 =
      some (KA.cpuProperty,frame (status r) (spilled r st) m) ∧
      Saved b (status r) (spilled r st) m i ∧
      Query (status r) localSP localSP statusKey 6 statusRet := by
  have eq := enterRaw (Cpus.context p) r st m
  unfold incoming at eq
  rw [set_known _ _ _ h.stack,set_known _ _ _ arg,set_known _ _ _ ra] at eq
  have spill : read (spilled r st) 0x3d10 8 = r.get 8 := read_write _ _ _
  have keep (j : Nat) (lo : 0x3d20 ≤ j) : spilled r st j = st j := by
    rw [spilled,write,ite_eq_right (by omega),write,ite_eq_right (by omega)]
  refine ⟨eq,⟨rfl,rfl,?_,⟨rfl,h.gp,?_,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩,
    data.stable keep⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [spilled,read_other _ _ _ _ (by decide),read_write]
  exact (congrArg (BitVec.extractLsb' 0 32) spill).trans h.count

end Usable
end M0.Runtime.Allocation.Processors
