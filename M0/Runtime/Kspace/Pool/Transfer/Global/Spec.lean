import M0.Runtime.Kspace.Pool.Transfer.Global.Entry
import M0.Runtime.Kspace.Pool.Transfer.Global.Layout
import M0.Runtime.Kspace.Pool.Serve.Spec
import M0.Runtime.Kspace.Pool.Success.Fields

/-! Call the global allocator at any aligned depth. The input is a
view of the global lists, with no condition on tags owned elsewhere.
The output distinguishes an unsuccessful request from a returned
block whose entire interior was left available for later splitting. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Global
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open FrameAllocator.Lists (Model)
open GlobalSearch (selected)
open Serve (block current granted)
open Report (Word)

def result (m : Model) (req : Nat) := if granted m req then some (block m req) else none

abbrev Outside := Success.Unlisted

def Shared (q : PAddr) (n : Nat) :=
  initStackPA.toNat + initStackSize ≤ q.toNat ∧ apart ListId.counter 8 q n ∧
  apart buddyListsPA buddyListBytes q n ∧ q.toNat + n ≤ Input.Tail.apPA.toNat

structure Ready (b : BootConfig) (m : Model) (d req : Nat) (s : State) : Prop
    extends Input s d req where
  depth : 240 ≤ d
  lists : Stock.Buckets b s.mem m
  pub : Track.Published (Track.region b) s.mem
  dispatch : Finish.Dispatch s.mem
  interior : granted m req → Split.Interior b s.mem (block m req) (selected m req)
  room : granted m req → m.source.toNat + (selected m req - req) ≤ 2^63 - 1

structure Post (b : BootConfig) (m : Model) (d req : Nat) (s t : State) : Prop where
  regs : Caller.Restored s.regs t.regs
  effect : Caller.Effect s.mem t.mem d
  tag : t.regs.get 10 = if granted m req then 1 else 0
  addr : granted m req → t.regs.get 11 = block m req
  lists : Stock.Buckets b t.mem (current m req)
  interior : granted m req → Split.Interior b t.mem (block m req) req
  released : granted m req → Insertion.Released b t.mem (block m req)
  keep : ∀ {q n x}, Word s.mem q n x → Shared q n → Word t.mem q n x
  copy : Success.Preserves b m (current m req) s.mem t.mem
  outside : Success.PreservesOutside b m s.mem t.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (m : Model) (d req : Nat) (s : State) :
    Binary.Contract GF where
  entry := KA.globalAllocChunk
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b m d req s t⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Transfer.Global
