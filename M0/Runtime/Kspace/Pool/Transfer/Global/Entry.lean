import M0.Runtime.Kspace.Pool.Transfer.Global.Zero
import M0.Runtime.Kspace.Pool.Transfer.Layout
import M0.Runtime.Kspace.Pool.Transfer.Caller.Stack
import M0.Runtime.FrameAllocator.Lists.Transport

/-! The prologue owns only its thirteen saves. The count loads can
therefore use the original model, including when some lower buckets
belong to the local pool's pending allocation sequence. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Global
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def ptr (d : Nat) := Stack.addr (d-192)

structure Input (s : State) (d req : Nat) : Prop where
  stack : s.regs.get 2 = Stack.addr d
  src : s.regs.get 10 = Buddy.set
  order : s.regs.get 11 = ord req
  small : req < 32
  low : 192 ≤ d
  high : d ≤ initStackSize
  aligned : d % 8 = 0
  space : Walk.StackSpace s.mem

structure Selected (s t : State) (d req k : Nat) : Prop where
  sp : t.regs.get 2 = ptr d
  gp : t.regs.get 3 = s.regs.get 3
  set : t.regs.get 10 = Buddy.set
  order : t.regs.get 9 = ord req
  selected : k < 32 → t.regs.get 18 = ord k
  saved : Callee.Frame.Saved Miss.Frame.frameSize (ptr d) s.regs t.mem
  writes : Writes s.mem t.mem initStackPA initStackSize
  effect : Caller.Effect s.mem t.mem d

variable {s u t : State} {d req k : Nat} {counts : Nat → PAddr}

theorem Input.base (h : Input s d req) : s.regs.get 2 + Miss.frameShift = ptr d := by
  rw [h.stack,show (Miss.frameShift : PAddr) = -BitVec.ofNat 64 192 by kernel_rfl]
  exact Stack.minus h.low

theorem Input.frame (h : Input s d req) :
    Callee.Frame.Layout Miss.Frame.frameSize (ptr d) ∧
    (Callee.Frame.first Miss.Frame.frameSize (ptr d)).toNat = initStackPA.toNat + (d-192+88) := by
  have := h.low
  have := h.high
  have := h.aligned
  exact allocationLayout _ (by omega) (by omega)

theorem Input.push (h : Input s d req) :
    ∃ t, Early.run KA.globalAllocChunk s Global.push imageBank = some (beginPC req,t) ∧
      Miss.Frame.Post s t (ptr d) := by
  by_cases eq : req = 0
  · rw [beginPC,ite_eq_left eq]
    exact pushZero h.base h.frame.1 h.space (by rw [h.order,eq]; rfl)
  rw [beginPC,ite_eq_right eq]
  have nz : s.regs.get 11 ≠ 0 := by
    intro zero
    have small := h.small
    have hk := ord_nat (show req < 2^64 by omega)
    rw [← h.order,zero] at hk
    exact eq hk.symm
  exact Miss.Frame.runAt (push := GlobalCall.prologue) (test := GlobalCall.check)
    0x16a (by kernel_rfl) (by kernel_rfl) (by decide +kernel) (by kernel_rfl)
    h.base h.frame.1 h.space nz

theorem Input.edit (h : Input s d req) (post : Miss.Frame.Post s u (ptr d)) :
    Writes s.mem u.mem initStackPA initStackSize ∧ Caller.Effect s.mem u.mem d := by
  have pos := h.frame.2
  have := h.low
  have := h.high
  exact ⟨post.writes.widen (by omega) (by omega),
    post.writes.toShape,fun old lo _ => post.writes.keep old (.inl (by omega))⟩

theorem Input.search (h : Input s d req) (post : Miss.Frame.Post s u (ptr d))
    (read : ∀ i, req ≤ i → i < 32 → Word s.mem (PushFront.field i 16) 8 (counts i)) :
    Search.Ready imageBank Buddy.set counts req 32 u := by
  refine ⟨h.small,post.order.trans h.order,post.a0.trans h.src,?_⟩
  intro i lo hi
  have left := (Lists.fieldBounds hi (by decide : (16 : PAddr) ∈ [0,8,16,24])).1
  exact ⟨Buddy.legalVA hi 16,(h.edit post).1.keep (read i lo hi)
    (.inl (Nat.le_trans (by decide +kernel) left))⟩

def inspectFor (req : Nat) := if req = 0 then inspect else GlobalSearch.sites

theorem inspectRun (h : Search.Ready imageBank Buddy.set counts req 32 s)
    (first : Search.First counts req 32 k) :
    ∃ t, Route (inspectFor req) (beginPC req) s (exitSearch k) t ∧ Search.Post 32 k s t := by
  by_cases eq : req = 0
  · subst req; exact zeroRun h first
  obtain ⟨t,route,post⟩ := Search.run GlobalSearch.linked GlobalSearch.accept h first
  rw [beginPC,inspectFor,ite_eq_right eq,ite_eq_right eq]
  exact ⟨t,route,post⟩

theorem select (h : Input s d req)
    (read : ∀ i, req ≤ i → i < 32 → Word s.mem (PushFront.field i 16) 8 (counts i))
    (first : Search.First counts req 32 k) :
    ∃ t, Route (push ++ inspectFor req) KA.globalAllocChunk s (exitSearch k) t ∧
      Selected s t d req k := by
  obtain ⟨u,begin,frame⟩ := h.push
  obtain ⟨t,route,post⟩ := inspectRun (h.search frame read) first
  obtain ⟨writes,edit⟩ := h.edit frame
  exact ⟨t,(Route.exactRun begin).append route,
    (post.keeps 2 (by decide)).trans frame.sp,(post.keeps 3 (by decide)).trans frame.gp,
    (post.keeps 10 (by decide)).trans (frame.a0.trans h.src),
    (post.keeps 9 (by decide)).trans (frame.order.trans h.order),post.found,
    post.mem.symm ▸ frame.saved,post.mem.symm ▸ writes,post.mem.symm ▸ edit⟩

theorem restored {good : Bool} (post : ChunkReturn.Post good u s.regs t)
    (gp : u.regs.get 3 = s.regs.get 3) : Caller.Restored s.regs t.regs := by
  intro i hit
  by_cases eq : i = 3
  · subst i; exact post.gp.trans gp
  apply post.regs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit ⊢
  grind only

theorem Selected.miss (start : Selected s u d req k) (h : Input s d req) :
    ∃ t, Early.run GlobalReturn.emptyPC u (GlobalReturn.sites false) imageBank =
        some (jumpPc (s.regs.get 1),t) ∧ Caller.Restored s.regs t.regs ∧
      t.regs.get 10 = 0 ∧ t.mem = u.mem := by
  obtain ⟨t,path,post⟩ := returnEmpty start.saved start.sp h.base.symm rfl
  exact ⟨t,path,restored post start.gp,post.a0,post.mem⟩

end M0.Runtime.Kspace.Pool.Transfer.Global
