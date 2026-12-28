import M0.DeviceTree.Node.Record
import M0.Runtime.TailResult

/-! The fields of the original global FDT descriptor needed by the
CPU and memory discovery routines. All addresses are physical. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report M0.Rust.PostFdt

structure Descriptor (m : Memory) (pa : PAddr) (dt : File) : Prop where
  base : Word m globalPA 8 (Rust.linearVA pa)
  size : Word m (globalPA + 8) 8 (BitVec.ofNat 64 dt.size)
  start : Word m (globalPA + 24) 4 (BitVec.ofNat 32 (Fdt.word dt 8))
  strings : Word m (globalPA + 28) 4 (BitVec.ofNat 32 (Fdt.word dt 12))
  bytes : Word m (globalPA + 48) 4 (BitVec.ofNat 32 (Fdt.word dt 32))
  len : Word m (globalPA + 52) 4 (BitVec.ofNat 32 (Fdt.word dt 36))

theorem Descriptor.keep {m t : Memory} {pa : PAddr} {dt : File}
    (h : Descriptor m pa dt) (keep : ∀ {a n v}, Word m a n v → globalPA.toNat ≤ a.toNat → Word t a n v) :
    Descriptor t pa dt := by
  obtain ⟨base,size,start,strings,bytes,len⟩ := h
  refine ⟨keep base ?_,keep size ?_,keep start ?_,keep strings ?_,keep bytes ?_,keep len ?_⟩
  all_goals decide +kernel

end M0.Runtime.Node
