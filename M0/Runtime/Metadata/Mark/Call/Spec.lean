import M0.Runtime.Metadata.Mark.Call.Code
import M0.Runtime.Metadata.Mark.Stock
import M0.Runtime.Metadata.Mark.Select.Spec
import M0.Runtime.Metadata.Mark.Clip

/-! A successful call adds one interval to the descriptor stock,
preserving the region cursor and all live words outside its stack
writes and the frame descriptors. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL M0.Early M0.Mapped Allocation FrameMeta

structure Preserved (m t : Memory) : Prop where
  shape : Shape m t
  keep : ∀ {a k x}, Report.Word m a k x →
    apart (physical (Unused.sp+24)) 104 a k → apart (physical Unused.sp) 8 a k →
    apart (physical (metaSP+88)) 24 a k →
    a.toNat+k ≤ Input.Tail.apPA.toNat → Report.Word t a k x

theorem Preserved.same {m t : Memory} (h : t = m) : Preserved m t := by
  subst t
  exact ⟨.refl _,fun w _ _ _ _ => w⟩

theorem Preserved.trans {m n t : Memory} (h : Preserved m n) (k : Preserved n t) :
    Preserved m t :=
  ⟨h.shape.trans k.shape,fun w a b c d => k.keep (h.keep w a b c d) a b c d⟩

end M0.Runtime.Metadata.Mark

namespace M0.Runtime.Metadata.Mark.Call
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow Pools M0.Regions.Normalize
open FrameMeta (metaSP)
open Cursors (afterMetadata)

set_option maxHeartbeats 1300000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Cursors} {done : List Kind} {n i : Nat}
    {r : FreeRAM} {s t : State} {j : Job} {x : Region}

structure Ready (b : BootConfig) (c : Cursors) (done : List Kind) (j : Job)
    (i : Nat) (x : Region) (s : State) : Prop
    extends Select.Loaded i (Track.region b).start x s where
  stock : Stock b c done s.mem
  sp : s.regs.get 2 = metaSP
  info : s.regs.get 9 = Select.point
  span : clip b x = interval b j.kind
  active : enabled b j.kind
  new : j.kind ∉ done

structure Post (b : BootConfig) (c : Cursors) (done : List Kind) (j : Job)
    (i : Nat) (s t : State) : Prop extends Registers t.regs i where
  stock : Stock b c (j.kind :: done) t.mem
  sp : t.regs.get 2 = metaSP
  gp : t.regs.get 3 = s.regs.get 3
  info : t.regs.get 9 = Select.point
  preserved : Preserved s.mem t.mem

open Iris
def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (c : Cursors) (done : List Kind) (j : Job)
    (i : Nat) (s : State) : Binary.Contract GF where
  entry := pc j
  exitPC := Select.nextPC
  code := rows j
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b c done j i s t⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Mark.Call
