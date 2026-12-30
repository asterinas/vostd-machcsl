import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Finish

/-! The two temporary stores are contained in the eventual
argument block. All stack data outside that block survives. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Item
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old pa : PAddr}
    {d k : Nat} {n : BitVec 16}

open Setup (sp localPA)

theorem post (h : Ready s d limit pa) : Post s (result s d limit pa) d limit pa := by
  have set := scratchWrites h.layout s.mem limit
  obtain ⟨out,writtenBytes⟩ := fields h.layout (readyScratch h) pa
  have edit : Writes s.mem (result s d limit pa).mem (localPA d 8) 16 :=
    (set.widen (by omega) (by omega)).trans writtenBytes
  refine ⟨h.stack,rfl,rfl,rfl,?_,out,fun ok => edit.has (h.space ok),edit⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨h₁,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩ := hk
  simp only [result,called,written,current,recovered,staged,decoded,fetched,tested,
    State.set,RegMap.get,RegMap.set,ite_eq_right h₁,ite_eq_right h₁₀,ite_eq_right h₁₁,
    ite_eq_right h₁₂,ite_eq_right h₁₃,ite_eq_right h₁₄,ite_eq_right h₁₅]

end M0.Runtime.Kspace.Table.DirectMap.PTE.Item
