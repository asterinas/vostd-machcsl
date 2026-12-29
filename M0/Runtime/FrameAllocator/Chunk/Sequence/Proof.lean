import M0.Runtime.FrameAllocator.Chunk.Sequence.Spec
import M0.Runtime.FrameAllocator.Lists.Proof
import M0.Runtime.FrameAllocator.Lists.Trace
import M0.Runtime.FrameAllocator.Lists.Partition

/-! The address geometry decides the buddy test. After insertion the
remaining suffix still has its unused cells. Any preceding job ends
strictly before this suffix, and any preceding block in this job had
the same endpoint at the time its order was chosen. -/
namespace M0.Runtime.FrameAllocator.Chunk.Sequence
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Buddy (order)
open Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {b : BootConfig} {img : Image} {r : RegMap} {lo bytes stop : PAddr}
    {s t u : State} {first : Bool} {model final : Model} {m n : Memory}

theorem charge (model : Model) (lo bytes : PAddr) :
    (model.add lo (order lo bytes)).amount + rest lo bytes = model.amount + bytes := by
  change model.amount + length lo bytes + (bytes - length lo bytes) = _
  rw [BitVec.add_assoc,BitVec.add_comm (length lo bytes),BitVec.sub_add_cancel]

theorem lastCharge (model : Model) (done : rest lo bytes = 0) :
    model.amount + Buddy.size (order lo bytes) = model.amount + bytes := by
  have eq := charge model lo bytes
  rw [done,show (0 : PAddr) = 0#64 by rfl,BitVec.add_zero] at eq
  exact eq

namespace Ready

variable (h : Ready b img r lo bytes stop model t.mem)
include h

theorem request (call : Invoked s t first lo bytes) :
    Lists.Ready b t lo (order lo bytes) model := by
  have finish := h.finish
  have enough := call.range.positive
  obtain ⟨frame,cell⟩ := h.pages lo (Nat.le_refl _) (by omega) call.range.aligned
  exact ⟨call.ready,h.published,frame,cell,h.lists,h.prior.other call.range h.finish⟩

theorem advance (range : Buddy.Range lo bytes) (step : Lists.Post b t u lo (order lo bytes) model) :
    Ready b img r (following lo bytes) (rest lo bytes) stop (model.add lo (order lo bytes)) u.mem := by
  have advance := progress range
  refine ⟨advance.exactEnd.trans h.finish,h.saved.returned step.returned,
    step.returned.ro h.ro,step.published h.published,?_,step.lists,h.prior.add range h.finish⟩
  intro a before last aligned
  have move := advance.step
  have pos := chunkPos (order lo bytes)
  obtain ⟨f,cell⟩ := h.pages a (by omega) last aligned
  exact ⟨f,step.cell f (by intro eq; subst a; omega) cell⟩

theorem complete (range : Buddy.Range lo bytes) (done : rest lo bytes = 0) :
    following lo bytes = stop := by
  have eq := (progress range).exactEnd
  rw [done,show (0 : PAddr).toNat = 0 by rfl,Nat.add_zero] at eq
  exact BitVec.eq_of_toNat_eq (eq.trans h.finish)

end Ready

theorem Trace.preserve (h : Trace b lo bytes model final m n) (P : Memory → Prop)
    (initial : P m) (keep : ∀ {x y : State} {amount}, PushChunk.Returned x y amount →
      P x.mem → P y.mem) : P n := by
  induction h with
  | last _ push _ => exact keep push.returned initial
  | step _ push _ _ ih => exact ih (keep push.returned initial)

theorem Trace.descriptor (h : Trace b lo bytes model final m n) {a : PAddr}
    (frame : Slot.Frame b a) (clear : Word m (Slot.pa b a 7) 8 0)
    (outside : ∀ k, (⟨a,k⟩ : Lists.Block) ∉ Lists.blocks lo bytes) : Lists.Copy b m n a := by
  induction h with
  | @last lo bytes s t model range push _ =>
    rw [Lists.blocks_cons range] at outside
    exact push.descriptor frame
      (fun eq => outside (order lo bytes) (by rw [eq]; exact List.mem_cons_self)) clear
  | @step lo bytes s t m model final range push _ _ ih =>
    rw [Lists.blocks_cons range] at outside
    have ne : lo ≠ a := fun eq => outside (order lo bytes) (by rw [eq]; exact List.mem_cons_self)
    have keep : Lists.Copy b s.mem t.mem a := push.descriptor frame ne clear
    exact fun {_ _} w ok => keep.trans (ih (keep clear (by decide))
      (fun k hit => outside k (List.mem_cons_of_mem _ hit))) w ok

theorem Trace.cell (h : Trace b lo bytes model final m n) {a : PAddr}
    (frame : Slot.Frame b a) (initial : Slot.Cell b m a)
    (later : lo.toNat + bytes.toNat ≤ a.toNat) : Slot.Cell b n a := by
  refine Lists.Copy.cell (h.descriptor frame (initial.side 7 (by decide) (by decide) (by decide))
    ?_) initial
  intro k hit
  have bound := ((Lists.covers h.range).member hit).2.1
  exact Nat.not_lt_of_ge (Nat.le_trans bound later) (Lists.Block.lt ⟨a,k⟩)

namespace Post
variable (h : Post b r lo bytes stop model s t)
include h

theorem preserve (P : Memory → Prop) (initial : P s.mem)
    (keep : ∀ {x y : State} {amount}, PushChunk.Returned x y amount → P x.mem → P y.mem) :
    P t.mem := by
  obtain ⟨_,trace,_⟩ := h.trace
  exact trace.preserve P initial keep

theorem shape : Shape s.mem t.mem :=
  h.preserve (Shape s.mem) (.refl _) (fun push old => old.trans push.shape)

theorem ro (old : ReadOnly img s.mem) : ReadOnly img t.mem :=
  h.preserve (ReadOnly img) old (fun push prior => push.ro prior)

theorem keep {a k x} (old : Word s.mem a k x)
    (save : apart (physical (Insert.sp+88)) 104 a k := by decide +kernel)
    (scratch : apart (physical Insert.dst) 16 a k := by decide +kernel)
    (counter : apart ListId.counter 8 a k := by decide +kernel)
    (pool : apart buddyListsPA buddyListBytes a k := by decide +kernel)
    (below : a.toNat+k ≤ Input.Tail.apPA.toNat := by decide +kernel) : Word t.mem a k x :=
  h.preserve (fun m => Word m a k x) old
    (fun push before => push.keep before save scratch counter pool below)

theorem published (old : Track.Published (Track.region b) s.mem) :
    Track.Published (Track.region b) t.mem :=
  ⟨h.keep old.beginAt,h.keep old.endAt⟩

theorem cell {a : PAddr} (frame : Slot.Frame b a) (old : Slot.Cell b s.mem a)
    (later : lo.toNat + bytes.toNat ≤ a.toNat) : Slot.Cell b t.mem a := by
  obtain ⟨_,trace,_⟩ := h.trace
  exact trace.cell frame old later

end Post
end M0.Runtime.FrameAllocator.Chunk.Sequence
