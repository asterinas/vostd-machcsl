import M0.Runtime.Allocation.CountDescriptor
import M0.DeviceTree.Node.CpuFind
import M0.Runtime.Allocation.CountCopyLoop

/-! The register saves of count_processors and of Fdt.cpus both fit
in the actual first boot stack span. Carry the global descriptor and
all RAM words beyond the image to the call of node_find. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize M0.Runtime.Report M0.Runtime.Geometry
open M0.Rust.PostFdt

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

def StackHead (m : Memory) := ∃ st rest, m = Node.Cpus.memory st rest

variable {b : BootConfig} {m t : Memory} {s : State} {pa : PAddr} {dt : File}

theorem StackHead.keep (h : StackHead m) (eq : t.map View.area = m.map View.area) : StackHead t := by
  obtain ⟨st,rest,rfl⟩ := h
  rcases t with _ | ⟨⟨a,n,bytes⟩,ts⟩
  · contradiction
  have same := (List.cons.inj eq).1
  obtain ⟨addr,len⟩ := View.Interval.mk.inj same
  have loc : a = initStackPA := BitVec.eq_of_toNat_eq addr
  change n = initStackSize at len
  subst a n
  exact ⟨bytes,ts,rfl⟩

theorem StackHead.work (h : StackHead m) : Work m := by
  obtain ⟨st,rest,rfl⟩ := h
  apply View.available_cons.mpr
  left
  change (View.Interval.mk (KA.highPA sp).toNat 0x1c8).inside ⟨initStackPA.toNat,initStackSize⟩
  unfold View.Interval.inside
  decide +kernel

theorem toSearch {allowHigh : Bool} (p : Plan b allowHigh) (prefer : Prefer (layoutFor b))
    (h : Selection.BeforeLog b s) (stack : StackHead s.mem) (data : Node.Descriptor s.mem pa dt)
    (bound : Fdt.word dt 8 + Fdt.word dt 36 ≤ dt.size) (small : dt.size < 2^64) :
    ∃ t, program.run b.ram Allocator.callPC s (Selection.toCpus b + 3) = some (KA.nodeFind,t) ∧
      Node.Cpus.Started b pa dt t ∧ Preserved s.mem t.mem := by
  obtain ⟨u,left,ready,post⟩ := fromSelectionKeep p prefer h
  obtain ⟨t,right,started,safe⟩ := Node.Cpus.search p ready (stack.keep post.shape)
    (post.descriptor data) bound small
  have run := transfer left right
  refine ⟨t,run,started,runShape run,?_⟩
  intro a n v w stable away lo
  exact safe (post.keep w stable away lo) (by omega)

end M0.Runtime.Allocation.Processors
