import M0.Runtime.Kspace.Table.Boot.KernelExit.Proof
import M0.Runtime.Kspace.Table.Boot.KernelOnce.Caller
import M0.Runtime.Kspace.Table.Cursor.Entry
import M0.Runtime.Kspace.Record.Upper

/-! The Once slow path returns straight into dec_guard_count. Its two
published fields are disjoint from the CPU-local counter. The next PC
is the return instruction, with the actual stack values in registers. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelExit
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2800000
set_option maxRecDepth 65536

variable {b : BootConfig} {s u t : State}
  {x : BitVec 32} {r : RegMap}

structure Released (s t : State) : Prop where
  trace : ∃ u x r, KernelOnce.Result s u cursorDepth ∧
    Ready u (Stack.addr cursorDepth) KA.cpuLocal x r ∧ Post u t (Stack.addr cursorDepth) KA.cpuLocal x r

theorem Released.fields (h : Released s t) :
    Word t.mem KernelFields.tablePA 8 (s.regs.get 8) ∧
    Word t.mem (KernelFields.tablePA + 8) 1 2 := by
  obtain ⟨u,x,r,pub,_,out⟩ := h.trace
  have edit := out.writes
  rw [Guard.counter,pub.gp] at edit
  exact ⟨edit.keep pub.data (by decide +kernel),edit.keep pub.flag (by decide +kernel)⟩

theorem slotsAvailable (pub : KernelOnce.Result s u cursorDepth) (caller : Record.Upper s.mem) :
    ∀ c ∈ slots, Has u.mem (physical (Stack.addr cursorDepth + c.2.signExtend 64)) 8 := by
  obtain ⟨_,push,change⟩ := pub.writes
  have shape := push.toShape.trans change.toShape
  have split : ∀ c ∈ slots, c = (1,408) ∨ c = (8,400) ∨ c = (9,392) ∨ c = (18,384) ∨ c = (19,376) ∨
      (Span.mk initStackPA initStackSize (fun _ => 0)).covers
        (physical (Stack.addr cursorDepth + c.2.signExtend 64)) 8 = true := by decide +kernel
  intro c hit
  rcases split c hit with rfl | rfl | rfl | rfl | rfl | inside
  · exact shape.has ⟨_,caller.ra⟩
  · exact shape.has caller.fp
  · exact shape.has caller.s1
  · exact shape.has caller.s2
  · exact shape.has caller.s3
  exact pub.space inside

theorem ready (pub : KernelOnce.Result s u cursorDepth) (caller : Record.Upper s.mem) :
    ∃ x r, Ready u (Stack.addr cursorDepth) KA.cpuLocal x r := by
  have fits : Fits (Stack.addr cursorDepth) := by decide +kernel
  obtain ⟨r,saved⟩ := savedOfSpace fits (slotsAvailable pub caller)
  obtain ⟨x,hx⟩ := pub.guardWord
  refine ⟨x,r,pub.ra,pub.stack,pub.gp,⟨?_,?_⟩,?_,fits,saved⟩
  · rw [Guard.counter,pub.gp]; decide +kernel
  · rw [Guard.counter,pub.gp]; exact hx
  rw [Guard.counter,pub.gp]; decide +kernel

theorem Released.space (h : Released s t) : Walk.StackSpace t.mem := by
  obtain ⟨_,_,_,pub,_,out⟩ := h.trace
  exact fun valid => out.writes.has (pub.space valid)

theorem Released.count (h : Released s t) (prev : Word s.mem preemptPA 4 x) :
    Word t.mem preemptPA 4 (x-1) := by
  obtain ⟨_,y,_,pub,input,out⟩ := h.trace
  have kept := pub.keep (by constructor <;> decide +kernel) prev (by decide +kernel) (by decide +kernel)
  have read := input.counter.word
  have count := out.count
  rw [Guard.counter,pub.gp] at read count
  have eq : x = y := congrArg Prod.fst (Option.some.inj (kept.symm.trans read))
  rw [eq]
  exact count

/-- Every register loaded by the epilogue agrees with its stack slot
before publication, including the caller's return address. -/
theorem Released.saved (h : Released s t) {c : BitVec 5 × BitVec 12} (hit : c ∈ slots)
    {value : PAddr}
    (prev : Word s.mem (physical (Stack.addr cursorDepth + c.2.signExtend 64)) 8 value) :
    t.regs.get c.1 = value := by
  obtain ⟨_,_,_,pub,input,out⟩ := h.trace
  have bound : slots.all (fun i => decide (
      initStackPA.toNat + cursorDepth ≤ (physical (Stack.addr cursorDepth + i.2.signExtend 64)).toNat ∧
      apart KernelFields.tablePA 12 (physical (Stack.addr cursorDepth + i.2.signExtend 64)) 8)) = true :=
    by decide +kernel
  obtain ⟨lo,hi⟩ := of_decide_eq_true (List.all_eq_true.mp bound c hit)
  have kept := pub.keep (by constructor <;> decide +kernel) prev lo hi
  have read := (input.saved.2 c hit).2
  exact (out.restored _ (List.mem_map_of_mem hit)).trans
    (congrArg Prod.fst (Option.some.inj (read.symm.trans kept)))

theorem Released.returnAddress (h : Released s t) (caller : Record.Upper s.mem) :
    t.regs.get 1 = Record.returnPC :=
  h.saved (c := (1,408)) (by decide +kernel) caller.ra

end M0.Runtime.Kspace.Table.Boot.KernelExit
