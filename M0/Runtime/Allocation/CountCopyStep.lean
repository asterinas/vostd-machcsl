import M0.Code.Advance
import M0.Runtime.Allocation.CountState
import Batteries.Tactic.OpenPrivate

/-! The FDT iterator's local 80-byte copy follows the same compiled
memcpy loop as an AP page. Both addresses now use the kernel mapping. -/

namespace M0.Runtime.Allocation.Processors.Buffer
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report
open private loopBranch from M0.Runtime.Allocation.CopyStep

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

def src := sp + 0x40
def dst := sp + 0x90
def source := KA.highPA src
def target := KA.highPA dst
def copyEnd := dst + 80
def ret := rv_pc% KA.processorCount [30]

structure Regs (r : RegMap) (i : Nat) : Prop where
  link : r.get 1 = ret
  stack : r.get 2 = sp - 16
  start : r.get 11 = src
  size : r.get 12 = 80
  last : r.get 13 = copyEnd
  dest : r.get 14 = wordAt dst i
  bytes : r.get 15 = 80
  ptr : r.get 16 = wordAt src i

variable {b : BootConfig} {m : Memory} {r : RegMap} {i : Nat} {v : PAddr}

theorem Regs.succ (h : Regs r i) (v : PAddr) : Regs (moved r v) (i+1) := by
  refine ⟨h.link,h.stack,h.start,h.size,h.last,?_,h.bytes,?_⟩
  · change r.get 14 + 8 = _
    rw [h.dest,wordAt_succ]
  change r.get 16 + 8 = _
  rw [h.ptr,wordAt_succ]

private theorem geometry : ∀ i : Fin 10,
    physical (wordAt src i) = wordAt source i ∧ Early.legal (wordAt src i) 8 imageBank = true ∧
    physical (wordAt dst i) = wordAt target i ∧ Early.legal (wordAt dst i) 8 imageBank = true ∧
    (wordAt dst (i.val + 1)).ult copyEnd = decide (i.val + 1 < 10) := by decide +kernel

theorem step {allowHigh : Bool} (p : Plan b allowHigh) (h : Regs r i) (hi : i < 10)
    (read : Word m (wordAt source i) 8 v) (write : Has m (wordAt target i) 8) :
    program.step b.ram copyPC ⟨r,m⟩ =
      some ((if i+1 < 10 then copyPC else copyExit), ⟨moved r v,put (wordAt target i) 8 v m⟩) := by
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
  have sa : r.get 16 + BitVec.signExtend 64 (0#12) = wordAt src i := by
    rw [show BitVec.signExtend 64 (0#12) = 0#64 by decide,BitVec.add_zero,h.ptr]
  have da : (r.set 17 v).get 14 + BitVec.signExtend 64 (0#12) = wordAt dst i := by
    change r.get 14 + 0#64 = _
    rw [BitVec.add_zero,h.dest]
  obtain ⟨ps,ls,pd,ld,test⟩ := geometry ⟨i,hi⟩
  rw [eq,load (op := .ld) (d := 17) (rs := 16) (k := 0) sa ps (p.legal _ 8 ls) read
    (by decide),Option.bind_some]
  change suffixRun memcpyImpl_at46 1 b.ram ((rv_next% copyPC [1]), ⟨r.set 17 v,m⟩) = _
  rw [out,store (op := .sd) (rs := 14) (rt := 17) (k := 0) da pd (p.legal _ 8 ld) write,
    Option.bind_some]
  change suffixRun memcpyImpl_at46 2 b.ram ((rv_next% copyPC [2]), ⟨r.set 17 v,put (wordAt target i) 8 v m⟩) = _
  rw [tail,applyWord_eq,applyWord_eq,loopBranch,Option.bind_some]
  have hb : ((moved r v).get 14).ult ((moved r v).get 13) = decide (i+1 < 10) := by
    rw [(h.succ v).dest,(h.succ v).last]
    exact test
  unfold moved at hb
  simp only [hb,decide_eq_true_eq]
  rfl

end M0.Runtime.Allocation.Processors.Buffer
