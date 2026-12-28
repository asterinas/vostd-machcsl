import M0.DeviceTree.CPU.Walk
import M0.DeviceTree.Iterator.EndCount

/-! A list of local file checks proves the complete machine path from
the first child call to the AP allocation. Each iterator call is
checked independently of machine addresses, caller data and past calls. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Child
open Allocation.Processors Node.Cpus

structure Schedule where
  parent : Nat
  start : Nat
  items : List Item

def verify (img : Image) (dt : File) (parent expected : Nat) :
    List Item → Bool → Nat → Nat → Bool
  | [], first, pos, n =>
    !first && n == expected && decide (pos+4 ≤ Fdt.word dt 36) && Node.Property.token dt pos == 2
  | x :: xs, first, pos, n =>
    x.valid img dt first parent pos &&
      verify img dt parent expected xs false x.step.stop (n+x.kind.delta)

def Schedule.valid (q : Schedule) (img : Image) (dt : File) (expected : Nat) : Bool :=
  decide (Fdt.word dt (Fdt.word dt 8) ≠ 4) && verify img dt q.parent expected q.items true q.start 0

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {first : Bool}
  {r : RegMap} {st : Bytes} {n parent pos : Nat}

theorem enumerate (f : Files i img m) (p : Allocation.Plan i.config allowHigh)
    {xs : List Item} (atCall : At first i.config (Node.blob pa dt :: m) pa dt n parent pos r st)
    (h : verify img dt parent i.config.harts xs first pos n = true) :
    ∃ k t, program.run i.config.ram KA.fdtChild (Stack.frame r st (Node.blob pa dt :: m)) k =
      some (Allocation.invoke,t) ∧ Metadata.Arguments i.config t ∧
        ∃ xs, t.mem = Node.Cpus.memory xs (Node.blob pa dt :: m) := by
  induction xs generalizing first n pos r st with
  | nil =>
    simp only [verify,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,eq⟩,room⟩,stop⟩ := h
    subst n
    have pre : Live r i.config.harts ∧ Traversal i.config (memory st (Node.blob pa dt :: m)) :=
      atCall.before
    exact Runtime.Iterator.endCount p f.reader pre.1 pre.2.toHeld atCall.call.ra atCall.call.out
      atCall.call.arg atCall.cursor.current atCall.cursor.active room (Or.inl stop)
  | cons x xs ih =>
    obtain ⟨yes,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,v,w,left,post⟩ := runItem f p atCall yes
    obtain ⟨_,t,right,args⟩ := ih post tail
    exact ⟨_,t,Allocation.transfer left right,args⟩

end Child

end M0.Runtime.Reloc
