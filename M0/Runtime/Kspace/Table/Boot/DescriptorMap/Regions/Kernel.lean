import M0.Runtime.Format.KernelFields.Static
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Combine

/-! Discharge the region search using the published layout and
the original offset. These facts refer to physical memory reads. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open M0.Regions.Normalize
open PadIntegral (Read)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {s t u v z : State} {a lo hi : PAddr}
    {n i j : Nat} {rs : List Region} {m : Memory}

open DirectMap.Next (forward mask covered order)
variable {d : Nat} {pa len offset bytes : PAddr}

def kernelLength := KernelFields.length
def offsetPA := KernelFields.offsetPA

/-- Eight reads suffice. No read of any region after the kernel is needed. -/
structure Fields (m : Memory) : Prop where
  ready : Ready m 6 2
  row : KernelRow m 2 KA.linked.physBase kernelLength KA.linked.offset

theorem Fields.ofKernel (h : KernelFields m) : Fields m := by
  refine ⟨⟨⟨by decide +kernel,h.once⟩,⟨by decide +kernel,h.count⟩,
    by decide,by decide,?_,fun _ => ⟨by decide +kernel,h.kernel⟩⟩,
    ⟨by decide +kernel,h.start⟩,⟨by decide +kernel,h.size⟩,⟨by decide +kernel,h.loaded⟩⟩
  intro j lt
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · exact ⟨1,⟨by decide +kernel,h.first⟩,by decide⟩
  exact ⟨8,⟨by decide +kernel,h.second⟩,by decide⟩

theorem Fields.ofTable (table : Mark.Table (layoutFor b).regions m)
    (offset : Word m offsetPA 8 KA.linked.offset) : Fields m :=
  .ofKernel (.ofTable table offset)

def field (a : PAddr) (k : Nat) : Prop := Mark.field a k ∨ (a = offsetPA ∧ k = 8)

instance (a : PAddr) (k : Nat) : Decidable (field a k) := by unfold field; infer_instance

variable {m' : Memory}

theorem Fields.transport (h : Fields m)
    (keep : ∀ {a k v}, Word m a k v → field a k → Word m' a k v) : Fields m' := by
  have preserve {a k v} (read : Read imageBank m a k v) (hit : field (physical a) k) :
      Read imageBank m' a k v := ⟨read.1,keep read.2 hit⟩
  refine ⟨⟨preserve h.ready.once (by decide +kernel),preserve h.ready.count (by decide +kernel),
    h.ready.fits,h.ready.index,?_,fun lt => preserve (h.ready.hit lt) (by decide +kernel)⟩,
    preserve h.row.start (by decide +kernel),preserve h.row.size (by decide +kernel),
    preserve h.row.loaded (by decide +kernel)⟩
  intro j lt
  obtain ⟨tag,read,ne⟩ := h.ready.before j lt
  refine ⟨_,preserve read ?_,ne⟩
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> decide +kernel

theorem Fields.keep {x : PAddr} {k : Nat} (h : Fields m) (w : Writes m m' x k)
    (early : apart x k Report.info 0x3071) (loaded : apart x k offsetPA 8) : Fields m' := by
  apply h.transport
  intro a n v word slot
  apply w.keep word
  rcases slot with hit | ⟨rfl,rfl⟩
  · have endAt : M0.Rust.PostFdt.earlyPA.toNat + 1 = Report.info.toNat + 0x3071 := by
      decide +kernel
    unfold Mark.field at hit
    unfold apart at *
    omega
  exact loaded

theorem linkedRange :
    KA.linked.offset + KA.linked.physBase = KA.kernelBase ∧
    covered KA.kernelBase kernelLength = kernelLength ∧ order kernelLength = 1 := by
  decide +kernel

theorem kernelLevel (out : Called s t d KA.linked.physBase kernelLength KA.linked.offset) :
    t.regs.get 18 = KA.kernelBase ∧ t.regs.get 19 = kernelLength ∧ t.regs.get 15 = 1 := by
  rw [out.beginAt,out.size,out.level,linkedRange.1,linkedRange.2.1,linkedRange.2.2]
  exact ⟨rfl,rfl,rfl⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem runKernel (h : Fields s.mem) (room : Cursor.Room d)
    (stack : s.regs.get 2 = Stack.addr d) (space : Walk.StackSpace s.mem) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) kernelRows exitPC (t.own cpu) ∧
      Called s t d KA.linked.physBase kernelLength KA.linked.offset :=
  runReady cpu hc image access h.ready (by decide) h.row room stack space

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
