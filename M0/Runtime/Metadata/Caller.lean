import M0.Runtime.Metadata.Cells

/-! The saved caller of frame::meta::init straddles the split between
the boot stack and the saved FDT frame. Track each original register
individually so the proof does not require a single contiguous span. -/
namespace M0.Runtime.Metadata.Caller
open MachCSL M0.Early M0.Bare
open FrameMeta (metaSP)
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000

def callee : List (Reg × BitVec 12) :=
  [(1,344),(8,336),(9,328),(18,320),(19,312),(20,304),(21,296),
    (22,288),(23,280),(24,272),(25,264),(26,256),(27,248)]

def addr (c : Reg × BitVec 12) := physical (metaSP + c.2.signExtend 64)
def first := physical (metaSP + 248)

structure Saved (r : RegMap) (m : Memory) : Prop where
  ret : r.get 1 = (rv_pc% KA.ostdInit [69])
  stack : r.get 2 = KernelInit.linked.second
  gp : bootGP r
  read : ∀ c ∈ callee, Word m (addr c) 8 (r.get c.1)

def Held (m : Memory) : Prop := ∃ r, Saved r m

variable {m t : Memory} {r : RegMap}

theorem savedRange {c} (hit : c ∈ callee) :
    first.toNat ≤ (addr c).toNat ∧ (addr c).toNat + 8 ≤ first.toNat + 104 := by
  have ok : callee.all (fun c => decide (first.toNat ≤ (addr c).toNat ∧
      (addr c).toNat + 8 ≤ first.toNat + 104)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok c hit)

theorem Saved.transport (h : Saved r m)
    (keep : ∀ {a v}, Word m a 8 v → first.toNat ≤ a.toNat →
      a.toNat + 8 ≤ first.toNat + 104 → Word t a 8 v) : Saved r t :=
  ⟨h.ret,h.stack,h.gp,fun c mem =>
    keep (h.read c mem) (savedRange mem).1 (savedRange mem).2⟩

theorem Held.transport (h : Held m)
    (keep : ∀ {a v}, Word m a 8 v → first.toNat ≤ a.toNat →
      a.toNat + 8 ≤ first.toNat + 104 → Word t a 8 v) : Held t := by
  obtain ⟨r,saved⟩ := h
  exact ⟨r,saved.transport keep⟩

end M0.Runtime.Metadata.Caller
