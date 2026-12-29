import M0.Runtime.Allocation.FillCall
import M0.Runtime.Allocation.Memset.Proof

/-! At the AP call site the single aligned memset contract clears the
entire pointer allocation, including padding in the last page. -/
namespace M0.Runtime.Allocation
open MachCSL M0.Early M0.Runtime.Blocks

variable {b : BootConfig} {r : RegMap} {m : Memory}

abbrev Cleared (b : BootConfig) := Memset.Cleared (table b) (tableBytes b)

theorem fill {allowHigh : Bool} (p : Plan b allowHigh) (multi : 1 < b.harts)
    (limit : copiesStart b ≤ linearLimit) (h : FillArgs b r) (cells : TableSpace b m) :
    ∃ t : State, program.run b.ram fillStart ⟨r,m⟩ (4 + wordCount b + 3) =
        some (fillLink,t) ∧ FillLive b t.regs ∧ t.regs.get 3 = r.get 3 ∧
      Cleared b m t.mem (wordCount b) := by
  have region : Memset.Region b.ram (table b) (tableBytes b) := by
    have upper := Nat.le_trans p.startLimit (Nat.le_trans p.end_le (Nat.le_of_lt p.top.1))
    refine ⟨⟨Nat.le_of_lt p.bottom,by rw [p.tableEnd]; exact upper⟩,
      by rw [p.tableEnd]; exact limit,?_,Nat.le_trans (by decide) (p.minBytes multi),?_⟩
    · rw [p.base]
      have := p.layout.kernelPage
      omega
    rw [← p.words.1]
    omega
  have args : Memset.Args r (table b) fillLink (tableBytes b) :=
    ⟨h.link,h.target,h.zero,h.len⟩
  obtain ⟨t,trace,keep,cleared⟩ := Memset.run region args (by decide +kernel) cells
  exact ⟨t,trace.run,h.toFillLive.keep keep.keeps (keep 2 (by decide)) (keep 1 (by decide)),
    keep 3 (by decide),cleared⟩

end M0.Runtime.Allocation
