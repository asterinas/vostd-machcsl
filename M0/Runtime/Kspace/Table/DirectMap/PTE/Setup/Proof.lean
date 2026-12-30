import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Inspect

/-! Preserve the entry record and every unrelated register. The
counter update can reuse the lock, request and count via the
independent preservation lemmas in Frame. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {b : BootConfig} {d n : Nat} {a limit guard pte idx : PAddr} {m : Memory}

variable {old pa va : PAddr} {i : Nat}

theorem post (h : Ready b s a d limit old pa i va) :
    Post s (finalState s a limit d pa) a d limit old i := by
  have r := h.layout
  have edit := r.scratchWrites (pushed s d).mem limit pa
  have all : Writes s.mem (finalState s a limit d pa).mem (physical (sp d)) 48 :=
    (r.pushEdit s).trans (r.inside edit)
  have saved : Saved d s.regs (pushed s d).mem :=
    StackStores.spill s.regs (sp d) slots h.space r.saves.ready r.saves.apart (by decide +kernel)
  have tag : (first limit).tag = Cursor.level limit := by
    unfold first Cursor.level
    split <;> rfl
  refine ⟨h.lower,rfl,rfl,rfl,h.result,rfl,h.item,rfl,rfl,rfl,tag,?_,
    fun ok => all.has (h.space ok),r.preserve saved edit,r.record h.record all,all⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨k₂,k₅,k₆,k₈,k₉,k₁₁,k₁₃,k₁₄,k₁₅,k₁₆,k₁₇⟩ := hk
  simp only [finalState,inspected,located,staged,written,fetched,obtained,current,
    unpacked,tested,loaded,pushed,State.set,RegMap.get,RegMap.set,ite_eq_right k₂,
    ite_eq_right k₅,ite_eq_right k₆,ite_eq_right k₈,ite_eq_right k₉,ite_eq_right k₁₁,
    ite_eq_right k₁₃,ite_eq_right k₁₄,ite_eq_right k₁₅,ite_eq_right k₁₆,ite_eq_right k₁₇]

end M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
