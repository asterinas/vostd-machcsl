import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Level
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.First
import M0.Runtime.Kspace.Table.Boot.Install.Series.Span

/-! Instantiate the equal-width interval at the descriptor iterator's
first request. No assumptions on the concrete RAM size are added. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris DirectMap Linear Linear.Fill
open Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {b : BootConfig}

theorem initialRange (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b) :
    Loop.RangeAt (base b) (descriptorStart b) (length b) ∧ length b ≠ 0 := by
  obtain ⟨fit,nz,paEnd,vaEnd⟩ := fits p small region
  obtain ⟨size,aligned,vaAligned⟩ := Page.fits_iff.mp fit
  exact ⟨⟨nz,paEnd,vaEnd,aligned,vaAligned,(arguments p small region).1.multiple⟩,
    by intro eq; rw [eq] at size; exact (by decide : ¬4096 ≤ 0) size⟩

theorem initialSpan (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b) :
    Install.Series.Span (width b) (base b) (descriptorStart b) (length b) :=
  ⟨(initialRange p small region).1,widthFits p small region,rfl⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
