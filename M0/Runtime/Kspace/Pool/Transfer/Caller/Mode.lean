import M0.Runtime.Kspace.Pool.Transfer.Caller.Machine

/-! The first allocation follows the prologue. On a retry the
original spill slots are still live, s4 is two and s5 is two
above the requested order. Both paths call the same allocator. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {α : Type} {w : Model α} {x y : α} {r : RegMap} {s t : State} {d k : Nat}
    {again : Bool}

def entryPC (again : Bool) := if again then resumePC else Transfer.entry
def returnPC (again : Bool) := if again then retryPC else testPC

structure Active (w : Model α) (x : α) (d k : Nat) (r : RegMap) (s : State) (again : Bool) :
    Prop extends Live w x r d s where
  src : s.regs.get 19 = w.src
  dst : s.regs.get 8 = w.dst
  order : s.regs.get 9 = ord k
  count : again → s.regs.get 20 = 2 ∧ s.regs.get 21 = ord (k+2)

inductive Enter (w : Model α) (x : α) (d k : Nat) : RegMap → State → Bool → Prop
  | first {s : State} (h : Ready w x d k s) : Enter w x d k s.regs s false
  | later {r : RegMap} {s : State} (h : Active w x d k r s true) : Enter w x d k r s true

structure Reply (w : Model α) (x : α) (d k : Nat) (r : RegMap) (s : State) (again : Bool)
    (out : Option PAddr) : Prop extends Active w x d k r s again where
  tag : s.regs.get 10 = if out.isSome then 1 else 0
  addr : ∀ {a}, out = some a → s.regs.get 11 = a

theorem Active.back {out : Option PAddr} (h : Active w x d k r s again) (room : Room w.reserve d k)
    (post : Allocated w y (d-64) out s t) : Reply w y d k r t again out := by
  refine ⟨⟨h.toLive.back room post.toPost,(post.regs 19 (by decide)).trans h.src,
    (post.regs 8 (by decide)).trans h.dst,(post.regs 9 (by decide)).trans h.order,?_⟩,
    post.tag,post.addr⟩
  intro yes
  exact ⟨(post.regs 20 (by decide)).trans (h.count yes).1,
    (post.regs 21 (by decide)).trans (h.count yes).2⟩

def resumed (s : State) (src : PAddr) (k : Nat) :=
  let u := (s.set 10 src).set 11 (ord k)
  (u.set 1 (PcRel.upper (rv_pc% KA.balanceToLocal [53]) KA.globalAllocChunk)).set 1 retryPC

theorem resumeRun (h : Active w x d k r s true) :
    Early.run resumePC s resume imageBank = some (KA.globalAllocChunk,resumed s w.src k) ∧
    Active w x d k r (resumed s w.src k) true := by
  refine ⟨?_,⟨h.toLive.change (t := resumed s w.src k) rfl rfl ?_,h.src,h.dst,h.order,h.count⟩⟩
  · apply Instruction.link (ops := rv_ops% resume) (by kernel_rfl)
    erw [PadIntegral.move w.src (by exact h.src),PadIntegral.move (ord k) (by exact h.order)]
    kernel_rfl
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

open Iris
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {p : Program GF} (m : Machine p w)
include m

theorem invoke (h : Enter w x d k r s again) :
    ∃ t, Exec p (entryPC again) s KA.globalAllocChunk t ∧
      Active w x d k r t again ∧ Effect s.mem t.mem d ∧
      t.regs.get 10 = w.src ∧ t.regs.get 11 = ord k ∧ jumpPc (t.regs.get 1) = returnPC again := by
  cases h with
  | first args =>
    obtain ⟨run,post⟩ := startAt args.toArgs args.space args.room.frame.toSlots
    obtain ⟨live,edit⟩ := startLive args
    refine ⟨_,m.linear run ?_,⟨live,post.source,post.destination,post.requested,
      fun h => False.elim (Bool.false_ne_true h)⟩,edit,post.fromPool,post.order,?_⟩
    · intro i hi
      simp only [Transfer.rows,code,List.map_append,List.mem_append] at hi ⊢
      grind only
    rw [post.ra]; decide +kernel
  | later args =>
    obtain ⟨run,live⟩ := resumeRun args
    refine ⟨_,m.linear run ?_,live,.refl _ _,rfl,rfl,?_⟩
    · intro i hi
      simp only [Transfer.rows,code,List.map_append,List.mem_append] at hi ⊢
      grind only
    change jumpPc retryPC = retryPC
    decide +kernel

theorem allocate {out : Option PAddr} (h : Enter w x d k r s again) (room : Room w.reserve d k)
    (small : k < 32) (call : w.alloc x k out y) :
    ∃ t, Exec p (entryPC again) s (returnPC again) t ∧
      Reply w y d k r t again out ∧ Effect s.mem t.mem d := by
  obtain ⟨u,start,live,edit,src,order,ra⟩ := invoke m h
  obtain ⟨al,hi,lo⟩ := room
  have stack := live.stack.trans (frameLayout _ al hi (by omega)).position
  obtain ⟨t,path,post⟩ := m.calls.alloc call small (d := d-64) (by omega) (by omega) (by omega)
    live.holds live.space stack src order
  rw [ra] at path
  exact ⟨t,start.trans path,live.back ⟨al,hi,lo⟩ post,edit.trans (post.effect.weaken (by omega))⟩

end M0.Runtime.Kspace.Pool.Transfer.Caller
