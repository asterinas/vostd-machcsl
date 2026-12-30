import M0.Runtime.Kspace.Pool.Acquire.Spec
import M0.Runtime.Kspace.Pool.GlobalCall.Spec
import M0.Runtime.Kspace.Pool.GlobalSearch.Spec

/-! The first global lookup starts with the published free lists. Its
exit depends on those lists, including the case of complete exhaustion.
The lock stays held and no block has been removed at this boundary. -/
namespace M0.Runtime.Kspace.Pool.Fallback
open MachCSL M0.Early Metadata FrameAllocator Iris
open Report (Word)

def entry := Acquire.entry
def rows := Acquire.rows ++ GlobalCall.rows ++ GlobalSearch.rows
def exitPC := GlobalSearch.exitPC

theorem size : rows.length = 52 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

structure Ready (b : BootConfig) (model : Lists.Model) (req : Nat) (s : State) : Prop where
  positive : 0 < req
  small : req < 32
  order : s.regs.get 9 = BitVec.ofNat 64 req
  global : s.regs.get 22 = Buddy.base
  sp : s.regs.get 2 = Pool.stack
  stack : Framed s.mem
  unlocked : Word s.mem Metadata.Borrow.buddyLockPA 4 0
  stored : Lists.Stored b s.mem model

structure Post (model : Lists.Model) (req : Nat) (s t : State) : Prop where
  trace : ∃ u v, Acquire.Post s u ∧ GlobalCall.Post u v Buddy.base Pool.stack ∧
    GlobalSearch.Post model req v t

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (model : Lists.Model) (req : Nat) (s : State) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC model req
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post model req s t⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Fallback
