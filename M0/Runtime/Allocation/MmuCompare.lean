import M0.Runtime.Allocation.Status
import M0.Runtime.Allocation.Compare.Link

/-! An MMU name of ten bytes is compared with "riscv,none".
Both outcomes use the linked memcmp and retain exactly the tally frame. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Usable

def diffRet := KA.usableHarts + 0xd0
def noneKey := KA.usableHarts+0xbe+0x1f000-0x73c

inductive Mode (b : BootConfig) (m : Memory) (a : PAddr) : Nat → Bool → Prop where
  | compare {enabled : Bool}
      (scan : ∀ st, ∃ steps z, Compare.Scan b (Cpus.memory st m) a noneKey 10 steps z ∧
        (Compare.narrowed z != 0) = enabled) : Mode b m a 10 enabled
  | other {n : Nat} (shorter : Ascii.idx n ≠ 10) : Mode b m a n true

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {i : Nat}

theorem compareMode {k : Nat} {z : PAddr} (h : Saved b r st m i) (link : r.get 1 = diffRet)
    (len : r.get 12 = 10) (cmp : Compare.Scan b (Cpus.memory st m) (r.get 10) (r.get 11) 10 k z) :
    ∃ q, program.run b.ram KA.memcmp (frame r st m) (k+1) = some (diffRet,frame q st m) ∧
      Saved b q st m i ∧ q.get 10 = z := by
  obtain ⟨q,path,kept,value⟩ := cmp.returnTo len (by decide) link
  refine ⟨q,path,h.keep ((kept 2 (by decide)).trans h.stack) (kept 3 (by decide)) ?_ (fun _ _ => rfl),value⟩
  intro d hd
  apply kept
  rcases hd with rfl | rfl | hd
  · decide
  · decide
  · omega

end Usable
end M0.Runtime.Allocation.Processors
