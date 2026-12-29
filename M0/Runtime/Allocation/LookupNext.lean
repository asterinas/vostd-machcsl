import M0.Code.Advance
import M0.Runtime.Allocation.LookupGate

/-! Continue to a later property when the previous key has a different
length. The slice must still contain a complete next property. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

variable {s : Bytes} {u : RegMap}

def continued (u : RegMap) (n : PAddr) := ((u.set 10 n).set 11 0).set 11 0

theorem skip (c : Runtime.Stack.Context) (l : Layout off out) (h : Regs r u off)
    (st : Bytes) (m : Memory) (len : read st (off+8) 8 = n) (nz : n ≠ 0) (flag : st (off+72) = 0) :
    program.run c.bank skipPC (frame u st m) 2 = some (loopPC,frame (continued u n) st m) ∧
      Regs r (continued u n) off := by
  have hi : 0x3d20 ≤ Runtime.Stack.size := by decide +kernel
  have before := l.before
  have al := l.aligned
  have head : program.run c.bank skipPC (frame u st m) 1 =
      some (flagPC,frame (u.set 10 n) st m) := by
    have cond : bcond .BEQ ((u.set 10 n).get 10) ((u.set 10 n).get 0) = false :=
      beq_eq_false_iff_ne.mpr nz
    rw [one Blocks.cpuProperty_at76]
    simp only [sites,Blocks.cpuProperty_at76,basic,Option.getD_some]
    rw [Ascii.restoreAt c 10 off 8 (rv_next% skipPC [1]) n h.sp al (by omega) len,
        Runtime.Stack.branch .BEQ 10 0 0xa false flagPC cond]
    rfl
  refine ⟨Program.chain (n := 1) head ?_,⟨h.sp,h.gp,h.tp,h.out,h.len,h.key,h.buf,h.four,h.nop,h.seven,h.prop,h.high⟩⟩
  have slot := Runtime.Stack.slot (off+72) (by omega) (by omega)
  have sb := byteSlot slot
  have addr' : effective (u.set 10 n) 2 72 = addr (off+72) := by
    change u.get 2 + BitVec.signExtend 64 (72#12) = _
    rw [h.sp]
    exact Runtime.Stack.plus off 72
  have flag' := nth_read st (off+72) 1 0 (by decide)
  rw [Nat.add_zero,nthByte_one,flag] at flag'
  rw [one Blocks.cpuProperty_at78]
  simp only [sites,Blocks.cpuProperty_at78,basic,Option.getD_some]
  rw [Runtime.Stack.stackLoad c .lbu 11 2 72 (addr (off+72)) (rv_next% flagPC [1]) (off+72) addr'
    (hl := sb.1) (hc := sb.2) (ho := slot.index)]
  simp only [Load.extend,Load.width,flag']
  rfl

end M0.Runtime.Allocation.Processors.Lookup
