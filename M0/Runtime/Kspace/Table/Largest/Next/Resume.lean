import M0.Runtime.Kspace.Table.Largest.Next.Spec
import M0.Runtime.Kspace.Table.DirectMap.Loop.Iterator
import M0.Runtime.Kspace.Table.DirectMap.Loop.Link

/-! Return from a cursor mapping. The nonempty exit prepares
the next call, using the same contract as the initial request. The empty
exit reaches the first instruction of the cursor destructor setup. -/
namespace M0.Runtime.Kspace.Table.Largest.Next
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris DirectMap
open Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {s t u z : State} {pa va n : PAddr} {d : Nat}

variable {c : Mapper}

structure IteratedAt (c : Mapper) (z u : State) (d : Nat) (pa va n : PAddr) : Prop where
  ready : Loop.ReadyAt c z d pa va n
  range : Loop.RangeAt pa va n
  post : Loop.PostAt c z u d pa va n

abbrev Iterated := IteratedAt .descriptors

theorem IteratedAt.gp (h : IteratedAt c z u d pa va n) : u.regs.get 3 = z.regs.get 3 :=
  h.post.gp

theorem IteratedAt.writes (h : IteratedAt c z u d pa va n) :
    Writes z.mem u.mem (physical (Stack.addr d + 208)) 16 := by
  have out := h.post
  unfold Loop.PostAt at out
  split at out
  · rw [out]; exact Writes.refl _ _ _
  obtain ⟨_,_,same,_,sent⟩ := out
  rw [← same]
  exact sent.writes

theorem IteratedAt.done (h : IteratedAt c z u d pa va n) (empty : n = 0) :
    u = z.set 10 pa := by
  have out := h.post
  rw [Loop.PostAt,ite_eq_left empty] at out
  exact out

theorem IteratedAt.again (h : IteratedAt c z u d pa va n) (more : n ≠ 0) :
    Largest.Next.PostAt c z u d pa va n := by
  have out := h.post
  rw [Loop.PostAt,ite_eq_right more] at out
  obtain ⟨v,ready,same,⟨gp,bounds⟩,sent⟩ := out
  exact ⟨⟨v,ready,sent,same,gp⟩,rootKept sent bounds⟩

theorem IteratedAt.root (h : IteratedAt c z u d pa va n) : u.regs.get 8 = z.regs.get 8 := by
  by_cases empty : n = 0
  · rw [h.done empty]; rfl
  exact (h.again empty).root

theorem IteratedAt.progress (h : IteratedAt c z u d pa va n) (more : n ≠ 0) :
    Loop.RangeAt (u.regs.get (Mapper.ahead c)) (u.regs.get (Mapper.virt c)) (u.regs.get (Mapper.len c)) ∧
    (u.regs.get (Mapper.len c)).toNat < n.toNat ∧
    (u.regs.get (Mapper.ahead c)).toNat = pa.toNat + (largest pa va n).width ∧
    (u.regs.get (Mapper.virt c)).toNat = va.toNat + (largest pa va n).width ∧
    (u.regs.get (Mapper.len c)).toNat + (largest pa va n).width = n.toNat := by
  have out := h.post
  rw [Loop.PostAt,ite_eq_right more] at out
  exact out.progressAt h.range more

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem resumeAt (call : Largest.Next.PostAt c s t d pa va n) (range : Loop.RangeAt pa va n)
    (more : n ≠ 0)
    (kept : ∀ k ∈ DirectMap.Enter.slots.map Prod.fst, z.regs.get k = t.regs.get k)
    (space : Borrow.Walk.StackSpace z.mem) (stack : z.regs.get 2 = Stack.addr d) :
    ∃ u, Binary.path phys K cpu cfg (Mapper.returnPC c) (z.own cpu)
      (Loop.rowsAt c)
      (Loop.targetPCAt c (n - (largest pa va n).word)) (u.own cpu) ∧
      IteratedAt c z u d (pa + (largest pa va n).word) (va + (largest pa va n).word)
        (n - (largest pa va n).word) := by
  obtain ⟨_,ready,sent,_⟩ := call.trace
  have before := Loop.afterPageAt kept space stack ready sent
  have rest := (range.progress more).range
  obtain ⟨u,path,out⟩ := Loop.runAt cpu hc image access before rest
  exact ⟨u,path,before,rest,out⟩

end M0.Runtime.Kspace.Table.Largest.Next
