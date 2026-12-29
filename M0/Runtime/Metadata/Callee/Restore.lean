import M0.Runtime.Metadata.Callee
import M0.Runtime.Metadata.Callee.Pop

/-! Common 128-byte epilogue for the segment constructors and
the frame allocator callback. The return target and stack base
are independent of the owning function. -/
namespace M0.Runtime.Metadata.Callee
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow

abbrev restoreOps := Frame.restoreOps 128
abbrev restored := Frame.restored 128

variable {r q : RegMap} {m t : Memory} {sp pc ra a : PAddr}

theorem Saved.keep {n : Nat} (h : Saved sp r m) (edit : Writes m t a n)
    (sep : slots.all (fun c =>
      decide (apart a n (physical (sp+c.2.signExtend 64)) 8)) = true := by decide +kernel) :
    Saved sp r t :=
  Frame.Saved.keep (size := 128) (sp := sp) (r := r) h edit sep

theorem restore {xs : List Site} (decoded : xs.map Site.instruction = restoreOps pc)
    (saved : Saved sp r m) (ptr : q.get 2 = sp)
    (base : sp + 128 = r.get 2) (ret : jumpPc (r.get 1) = ra) :
    Early.run pc ⟨q,m⟩ xs imageBank = some (ra,⟨restored r q,m⟩) :=
  Frame.restore (size := 128) decoded saved ptr base ret

theorem restored_regs (r q : RegMap) :
    ∀ k ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27], (restored r q).get k = r.get k :=
  Frame.restored_regs 128 r q

end M0.Runtime.Metadata.Callee
