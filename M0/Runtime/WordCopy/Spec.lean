import M0.Runtime.WordCopy.Frame.Spec

/-! A linked memcpy over disjoint high-mapping buffers. Values are
arbitrary. In particular, inactive Rust payloads and padding need
only occupy readable words. -/
namespace M0.Runtime.WordCopy
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Iris
open Geometry.Move (Call)
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t u : State} {dst src : PAddr} {n i : Nat} {c : Call}

structure Ready (s : State) (dst src : PAddr) (n : Nat) : Prop where
  dest : s.regs.get 10 = dst
  source : s.regs.get 11 = src
  len : s.regs.get 12 = bytes n
  long : 2 ≤ n
  valid : (Frame.call s dst src n).Valid
  cells : (Frame.call s dst src n).Cells s.mem

theorem Ready.args (h : Ready s dst src n) : Frame.Args s dst src n := by
  have high : dst.toNat + 8*n ≤ 0xffffffff80290000 := h.valid.2.1.2.1
  exact ⟨h.dest,h.source,h.len,h.valid.2.1.2.2,h.valid.1.2.2,h.long,by omega⟩

structure Post (s t : State) (dst src : PAddr) (n : Nat) : Prop extends Frame.Restored s t where
  writes : Writes s.mem t.mem (physical dst) (8*n)
  copy : ∀ i < n, ∃ v, Word s.mem (physical (wordAt src i)) 8 v ∧
    Word t.mem (physical (wordAt dst i)) 8 v

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (dst src : PAddr) (n : Nat) : Binary.Contract GF where
  entry := entry
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t dst src n⌝ ∗ t.own cpu

end M0.Runtime.WordCopy
