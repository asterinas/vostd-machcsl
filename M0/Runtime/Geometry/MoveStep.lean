import M0.Code.Advance
import M0.Runtime.Geometry.AlignRoute

/-! The compiled memcpy word loop for disjoint arrays in the high
kernel mapping. Both end pointers, alignment and physical access
checks follow from the interval bounds. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Move
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report
open M0.Runtime.Allocation
open private M0.Runtime.Allocation.loopBranch from M0.Runtime.Allocation.CopyStep

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def Window (a : PAddr) (n : Nat) :=
  0xffffffff80200000 ≤ a.toNat ∧ a.toNat + n ≤ 0xffffffff80290000 ∧ a.toNat % 8 = 0

instance (a : PAddr) (n : Nat) : Decidable (Window a n) := by unfold Window; infer_instance

variable {a : PAddr} {i n k : Nat} {b : BootConfig}

theorem Window.cell (h : Window a n) (p : Plan b allowHigh) (hi : 8 * i + k ≤ n) (hk : k = 1 ∨ k = 8) :
    physical (wordAt a i) = wordAt (phys a) i ∧ Early.legal (wordAt a i) k b.ram = true ∧
    (wordAt (phys a) i).toNat = (phys a).toNat + 8 * i := by
  obtain ⟨lo,up,align⟩ := h
  have off : (phys a).toNat = a.toNat - 0xffffffff00000000 := by
    unfold phys
    rw [BitVec.toNat_sub_of_le (by change 0xffffffff00000000 ≤ a.toNat; omega)]
    rfl
  have e : (wordAt a i).toNat = a.toNat + 8 * i := wordAt_eq (by omega)
  have f : (wordAt (phys a) i).toNat = (phys a).toNat + 8 * i := wordAt_eq (by omega)
  have g : 0xffffffff80200000 ≤ (wordAt a i).toNat := by omega
  have q : physical (wordAt a i) = wordAt (phys a) i := by
    rw [physical,ite_eq_left g]
    simp only [phys,wordAt,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [BitVec.add_comm (BitVec.ofNat 64 (8 * i))]
  refine ⟨q,p.legal _ k ?_,f⟩
  simp only [Early.legal,Early.mapped,ite_eq_left g,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,q,RamBank.contains,RamBank.limit,imageBank]
  rcases hk with rfl|rfl <;> omega

structure Call where
  src : PAddr
  dst : PAddr
  count : Nat
  stack : PAddr
  link : PAddr

namespace Call
def bytes (c : Call) := 8*c.count
def size (c : Call) := BitVec.ofNat 64 c.bytes
def source (c : Call) := phys c.src
def target (c : Call) := phys c.dst
def stop (c : Call) := c.dst+c.size

def Valid (c : Call) :=
  Window c.src c.bytes ∧ Window c.dst c.bytes ∧ 0 < c.count ∧
  apart c.target c.bytes c.source c.bytes

instance (c : Call) : Decidable (Valid c) := by unfold Valid apart; infer_instance

def Space (c : Call) (m : Memory) :=
  View.available m ⟨c.source.toNat,c.bytes⟩ ∧ View.available m ⟨c.target.toNat,c.bytes⟩

structure Regs (c : Call) (r : RegMap) (i : Nat) : Prop where
  link : r.get 1 = c.link
  stack : r.get 2 = c.stack - 16
  start : r.get 11 = c.src
  size : r.get 12 = c.size
  last : r.get 13 = c.stop
  dest : r.get 14 = wordAt c.dst i
  bytes : r.get 15 = c.size
  ptr : r.get 16 = wordAt c.src i

variable {c : Call} {m : Memory} {r : RegMap} {v : PAddr}

theorem Regs.succ (h : Regs c r i) (v : PAddr) : Regs c (moved r v) (i+1) := by
  refine ⟨h.link,h.stack,h.start,h.size,h.last,?_,h.bytes,?_⟩
  · change r.get 14 + 8 = _
    rw [h.dest,wordAt_succ]
  change r.get 16 + 8 = _
  rw [h.ptr,wordAt_succ]

theorem Valid.test (ok : Valid c) (hi : i ≤ c.count) :
    (wordAt c.dst i).ult c.stop = decide (i < c.count) := by
  have up : c.dst.toNat + 8*c.count ≤ 0xffffffff80290000 := ok.2.1.2.1
  change (wordAt c.dst i).ult (wordAt c.dst c.count) = _
  rw [BitVec.ult,wordAt_eq (by omega),wordAt_eq (by omega)]
  exact decide_eq_decide.mpr (by omega)

theorem step (p : Plan b allowHigh) (ok : Valid c) (h : Regs c r i) (hi : i < c.count)
    (read : Word m (wordAt c.source i) 8 v) (write : Has m (wordAt c.target i) 8) :
    program.step b.ram copyPC ⟨r,m⟩ =
      some ((if i+1 < c.count then copyPC else copyExit), ⟨moved r v,put (wordAt c.target i) 8 v m⟩) := by
  have eq : program.step b.ram copyPC ⟨r,m⟩ =
      (Act.run copyPC (rv_next% copyPC [1]) ⟨r,m⟩ (.load .ld 17 16 0) b.ram).bind
        (suffixRun memcpyImpl_at46 1 b.ram) := by kernel_rfl
  have out : suffixRun memcpyImpl_at46 1 b.ram ((rv_next% copyPC [1]), ⟨r.set 17 v,m⟩) =
      (Act.run (rv_next% copyPC [1]) (rv_next% copyPC [2]) ⟨r.set 17 v,m⟩ (.store .sd 14 17 0) b.ram).bind
        (suffixRun memcpyImpl_at46 2 b.ram) := by kernel_rfl
  have tail (t : Memory) : suffixRun memcpyImpl_at46 2 b.ram ((rv_next% copyPC [2]), ⟨r.set 17 v,t⟩) =
      (Act.run (rv_pc% KA.memcpyImpl [50]) copyExit
        ⟨((r.set 17 v).set 14 (applyWord (· + ·) (r.get 14) 8)).set 16
          (applyWord (· + ·) (r.get 16) 8),t⟩
        (.core (.simple (.branch .BLTU 14 13 0x1ff4))) b.ram).bind (suffixRun memcpyImpl_at46 5 b.ram) := by
    kernel_rfl
  have sa : r.get 16 + BitVec.signExtend 64 (0#12) = wordAt c.src i := by
    rw [show BitVec.signExtend 64 (0#12) = 0#64 by decide,BitVec.add_zero,h.ptr]
  have da : (r.set 17 v).get 14 + BitVec.signExtend 64 (0#12) = wordAt c.dst i := by
    change r.get 14 + 0#64 = _
    rw [BitVec.add_zero,h.dest]
  obtain ⟨ps,ls,_⟩ := ok.1.cell (i := i) (k := 8) p (by unfold bytes; omega) (Or.inr rfl)
  obtain ⟨pd,ld,_⟩ := ok.2.1.cell (i := i) (k := 8) p (by unfold bytes; omega) (Or.inr rfl)
  change physical (wordAt c.src i) = wordAt c.source i at ps
  change physical (wordAt c.dst i) = wordAt c.target i at pd
  rw [eq,load (op := .ld) (d := 17) (rs := 16) (k := 0) sa ps ls read
    (by decide),Option.bind_some]
  change suffixRun memcpyImpl_at46 1 b.ram ((rv_next% copyPC [1]), ⟨r.set 17 v,m⟩) = _
  rw [out,store (op := .sd) (rs := 14) (rt := 17) (k := 0) da pd ld write,
    Option.bind_some]
  change suffixRun memcpyImpl_at46 2 b.ram ((rv_next% copyPC [2]), ⟨r.set 17 v,put (wordAt c.target i) 8 v m⟩) = _
  rw [tail,applyWord_eq,applyWord_eq,M0.Runtime.Allocation.loopBranch,Option.bind_some]
  have hb : ((moved r v).get 14).ult ((moved r v).get 13) = decide (i+1 < c.count) := by
    rw [(h.succ v).dest,(h.succ v).last]
    exact ok.test hi
  unfold moved at hb
  simp only [hb,decide_eq_true_eq]
  rfl

end Call
end M0.Runtime.Geometry.Move
