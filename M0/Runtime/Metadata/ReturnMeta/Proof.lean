import M0.Code.Advance
import M0.Runtime.Metadata.ReturnMeta.Spec
import M0.Runtime.Metadata.Borrow.Finish.Proof

/-! One successful descriptor segment returns its two physical bounds.
The callee reloads the exact register slots written by its prologue. -/
namespace M0.Runtime.Metadata.ReturnMeta
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Borrow
open FrameMeta (metaSP)
open Scan (Interval)
open PadIntegral (Read)
open private M0.Runtime.Metadata.Borrow.Finish.pop from M0.Runtime.Metadata.Borrow.Finish.Proof

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

def ops : List Instruction :=
  [⟨entry,(rv_next% entry [1]),.load .lbu 10 2 88⟩,
   ⟨(rv_next% entry [1]),(rv_next% entry [2]),.core (.simple (.branch .BNE 10 0 0xbc))⟩,
   ⟨(rv_next% entry [2]),(rv_next% entry [3]),.load .ld 10 2 96⟩,
   ⟨(rv_next% entry [3]),popPC,.load .ld 11 2 104⟩] ++
  (Finish.loads popPC Caller.callee ++
    [⟨(rv_next% popPC [13]),(rv_next% popPC [14]),.core (.simple (.addi 2 2 352))⟩,
     ⟨(rv_next% popPC [14]),(rv_next% popPC [15]),.core (.jalr 0 1 0)⟩])

theorem decoded : sites.map Site.instruction = ops := by kernel_rfl

variable {r q : RegMap} {s : State} {x : Interval} {m : Memory}

theorem reloads (h : Caller.Saved r m) (sp : q.get 2 = metaSP) :
    ∀ c ∈ Caller.callee, Read imageBank m (q.get 2 + c.2.signExtend 64) 8 (r.get c.1) := by
  have ok : Caller.callee.all (fun c => legal (metaSP + c.2.signExtend 64) 8 imageBank) = true :=
    by decide +kernel
  intro c mem
  rw [sp]
  exact ⟨List.all_eq_true.mp ok _ mem,h.read c mem⟩

theorem run (h : Ready r s x) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post r s t x := by
  let q := ((s.regs.set 10 0).set 10 x.lo).set 11 x.hi
  have ptr : q.get 2 = metaSP := h.sp
  have base : (Finish.restored r q Caller.callee).get 2 +
      BitVec.signExtend 64 (352#12) = r.get 2 := by
    change q.get 2 + 352 = _
    rw [ptr,h.saved.stack]
    decide +kernel
  refine ⟨⟨(Finish.restored r q Caller.callee).set 2 (r.get 2),s.mem⟩,?_,rfl,?_,rfl,rfl,rfl⟩
  · apply Instruction.link decoded
    simp only [ops,List.cons_append,List.nil_append]
    erw [PadIntegral.load (op := .lbu) h.ok (by rw [h.sp]; rfl),
      PadIntegral.branch (dest := (rv_next% entry [58])) false (by decide +kernel) (by rfl) (by rfl),
      PadIntegral.load (op := .ld) h.lo (by change s.regs.get 2 + 96 = _; rw [h.sp]),
      PadIntegral.load (op := .ld) h.hi (by change s.regs.get 2 + 104 = _; rw [h.sp]),
      M0.Runtime.Metadata.Borrow.Finish.pop (r := r) (by decide +kernel) (reloads h.saved ptr),
      PadIntegral.adjust (r.get 2) base,
      PadIntegral.jump (dest := exitPC) (by change jumpPc (r.get 1) = _; rw [h.saved.ret]; decide +kernel)]
  intro k hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end M0.Runtime.Metadata.ReturnMeta
