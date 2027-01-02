import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Final
import M0.Runtime.Kspace.Table.Cursor.Child.Advance.Probe

/-! Once the parent has been released, its child's live header and the
remaining cache survive the optimistic probe. The frame and register
conditions can then be reused without looking at the initial call. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear
open Cursor.Child (arg refPtr)
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {owner : PAddr}
variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {x : BitVec 32} {i d : Nat} {xs : List PAddr}

variable {l : BitVec 8} {rank order : PAddr} {more : Bool}

structure Interval (s : State) (order lo hi : PAddr) : Prop where
  start : s.regs.get 19 = lo
  last : s.regs.get 24 = hi + (-1)
  orderReg : s.regs.get 21 = order
  orders : order = 1 ∨ order = 2 ∨ order = 3
  base : s.regs.get 26 = direct 0

structure Live (img : Image) (b : BootConfig) (owner : PAddr) (s z : State) (a fresh balance word : PAddr)
    (l : BitVec 8) (order : PAddr) (d : Nat) (source lo hi : PAddr) (xs : List PAddr) : Prop where
  stack : z.regs.get 2 = Cursor.New.sp d
  gp : z.regs.get 3 = s.regs.get 3
  interval : Interval z order lo hi
  descriptor : z.regs.get 22 = Slot.va fresh 0
  held : Cursor.Lock.HeldAt b z.mem fresh l
  count : Word z.mem (Slot.pa b fresh 0) 2 0
  space : Walk.StackSpace z.mem
  locals : Cursor.New.FrameArgs z.mem d source hi
  saved : ∀ {r}, Callee.Frame.Saved Cursor.New.sizeBytes (Cursor.New.sp d) r s.mem →
    Callee.Frame.Saved Cursor.New.sizeBytes (Cursor.New.sp d) r z.mem
  stock : Stock img b z.mem xs balance word owner
  keep : Preserved b s.mem z.mem a fresh d

structure Survey (img : Image) (b : BootConfig) (owner : PAddr) (s z : State) (a fresh balance word : PAddr)
    (l : BitVec 8) (order : PAddr) (d : Nat) (source lo hi : PAddr) (xs : List PAddr)
    (more : Bool) : Prop extends Live img b owner s z a fresh balance word l order d source lo hi xs where
  missing : more = true → z.regs.get 18 = Table.Enter.ord (Cursor.Child.slotAt 21 lo) ∧ z.regs.get 20 = 1

theorem Live.checked (h : Live img b owner s v a fresh old word l order d source lo hi xs)
    (out : Cursor.Child.Advance.Checked v z lo more) :
    Survey img b owner s z a fresh old word l order d source lo hi xs more := by
  refine ⟨⟨(out.kept 2 (by decide)).trans h.stack,(out.kept 3 (by decide)).trans h.gp,
    ⟨(out.kept 19 (by decide)).trans h.interval.start,(out.kept 24 (by decide)).trans h.interval.last,
    (out.kept 21 (by decide)).trans h.interval.orderReg,h.interval.orders,
    (out.kept 26 (by decide)).trans h.interval.base⟩,(out.kept 22 (by decide)).trans h.descriptor,
    ?_,?_,?_,?_,?_,?_,?_⟩,out.missing⟩
  all_goals rw [out.mem]
  · exact h.held
  · exact h.count
  · exact h.space
  · exact h.locals
  · exact fun orig => h.saved orig
  · exact h.stock
  exact h.keep

variable (out : Returned img b owner s v a fresh old word l rank d source hi xs)
    (moved : Cursor.Child.Advance.Post b v z a fresh)
include out

theorem Returned.ready (low : rank = 1 ∨ rank = 2) :
    Cursor.Child.Advance.Ready b v a fresh rank d := by
  obtain ⟨_,_,lock⟩ := out.parent.locked
  exact ⟨out.stack,out.tag,out.ptr,out.rank,low,out.guard,out.locals.bias,out.parent.frame,
    out.claim.frame.aligned,Segment.narrow ⟨_,lock⟩ (by decide)⟩

include moved

theorem Returned.check (low : rank = 1 ∨ rank = 2) (range : Interval s order lo hi) :
    Cursor.Child.Advance.Check z fresh rank order lo hi :=
  ⟨(moved.kept 20 (by decide)).trans out.rank,low,
    (moved.kept 21 (by decide)).trans ((out.kept 21 (by decide)).trans range.orderReg),
    range.orders,moved.tag,moved.page,moved.guard,
    (moved.kept 19 (by decide)).trans ((out.kept 19 (by decide)).trans range.start),
    (moved.kept 24 (by decide)).trans ((out.kept 24 (by decide)).trans range.last),
    (moved.kept 26 (by decide)).trans ((out.kept 26 (by decide)).trans range.base)⟩

theorem Returned.claimed (p : Plan b) (diff : fresh ≠ a) : ClaimedChild b z.mem fresh l := by
  apply out.claim.keep p moved.edit
  have pos := Unlock.flag_nat out.parent.frame p
  have gap := AllocEntry.Success.slotsApart p out.claim.frame out.parent.frame (Ne.symm diff)
  unfold apart at gap ⊢
  omega

theorem Returned.retains (p : Plan b) (layout : Cursor.New.Layout d) (away : a ∉ xs)
    (range : Interval s order lo hi) (low : rank = 1 ∨ rank = 2)
    (held : Cursor.Lock.HeldAt b z.mem fresh (l-1)) (zero : Word z.mem (Slot.pa b fresh 0) 2 0) :
    Live img b owner s z a fresh (old-4096) word (l-1) order d source lo hi xs := by
  have chk := out.check moved low range
  have high := Unlock.flag_high out.parent.frame p
  have upper := layout.room.upper
  have dep := layout.depth
  have below := Cursor.Dfs.Root.stackBelow
  have pos := Unlock.flag_nat out.parent.frame p
  refine ⟨(moved.kept 2 (by decide)).trans out.stack,
    (moved.kept 3 (by decide)).trans (out.kept 3 (by decide)),
    ⟨chk.start,chk.last,chk.orderReg,chk.orders,chk.base⟩,moved.guard,held,zero,
    fun hit => moved.edit.has (out.space hit),?_,?_,
    out.stock.descriptor p out.parent.frame away moved.edit (by omega) (by omega),?_⟩
  · apply Cursor.New.Pack.copyLocals out.locals
    intro j al small value old
    have off := (layout.slot j al (by omega)).2
    exact moved.edit.keep old (.inr (by omega))
  · intro r prior
    apply Cursor.New.Pack.copySaved layout (out.saved prior)
    intro q value old lo hi
    exact moved.edit.keep old (.inr (by omega))
  refine ⟨fun prior lo hi => moved.edit.keep (out.keep.upper prior lo hi) (.inr (by omega)),?_⟩
  intro addr ne diff base
  exact (out.keep.idle ne diff base).descriptor p out.parent.frame (Ne.symm ne)
    moved.edit (by omega) (by omega)

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Returned.live (p : Plan b) (layout : Cursor.New.Layout d) (away : a ∉ xs)
    (diff : fresh ≠ a) (range : Interval s order lo hi) (low : rank = 1 ∨ rank = 2) :
    owns (GF := GF) z.mem ⊢ ⌜Live img b owner s z a fresh (old-4096) word (l-1) order d source lo hi xs⌝ := by
  have child := out.claimed moved p diff
  iintro Hm
  ihave %fields := claimedHeader p child $$ Hm
  ipureintro
  exact out.retains moved p layout away range low fields.1 fields.2

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
