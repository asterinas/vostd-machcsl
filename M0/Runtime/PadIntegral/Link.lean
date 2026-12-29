import M0.Code.Advance
import M0.Runtime.PadIntegral.Proof
import M0.Runtime.PadIntegral.Sites
import M0.Runtime.PadIntegral.Slice
import M0.Runtime.Format.Info

/-! The two range endpoints use the same formatting code with different
stack frames and return PCs. The active formatter is above both frames. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped Iris
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4400000

def serial : PadIntegral.Formatter := ⟨KA.serialPort+2,vtable⟩

structure Endpoint where
  site : LogSite
  sp : PAddr
  top : Nat
  ret : PAddr

def Endpoint.buffer (e : Endpoint) : LowerHex.Buffer := ⟨e.sp,initStackPA,initStackSize,e.top⟩
def Endpoint.stack (e : Endpoint) := PadIntegral.stack e.buffer
def Endpoint.saved (e : Endpoint) (st : Bytes) := write st e.top 8 e.ret
def Endpoint.digits (e : Endpoint) (st : Bytes) (ds : List LowerHex.Byte) :=
  LowerHex.deposit (e.saved st) e.top ds
def Endpoint.output (e : Endpoint) (q : RegMap) (st : Bytes) (ds : List LowerHex.Byte) :=
  PadIntegral.written integralLayout e.buffer serial q (e.saved st) ds
def Endpoint.forward (e : Endpoint) (q : RegMap) :=
  PadIntegral.forwarded integralLayout e.stack serial q

def startAt (d : LogSite) : Endpoint := ⟨d,hexSP d,d.top - 0x108,(rv_next% rangePC [19])⟩
def endAt (d : LogSite) : Endpoint := ⟨d,rangeSP d,d.top - 0xe8,(rv_pc% KA.fmtWrite [124])⟩
def startFrame := startAt .metadata
def endFrame := endAt .metadata

structure Endpoint.Valid (e : Endpoint) : Prop where
  buf : LowerHex.BufferValid e.buffer Allocation.imageBank
  slots : PadIntegral.Valid e.stack Allocation.imageBank
  below : e.top+8 ≤ e.site.top - 0xe0
  addr : (physical (e.sp+24)).toNat - initStackPA.toNat = e.top
  hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical (e.sp+24)) 8 = true
  legal : Early.legal (e.sp+24) 8 Allocation.imageBank = true
  even : jumpPc e.ret = e.ret

theorem startValidAt (d : LogSite) : (startAt d).Valid := by
  cases d <;> exact ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel⟩,⟨by decide +kernel,by unfold PadIntegral.Slot; decide +kernel,
      by unfold PadIntegral.Slot; decide +kernel⟩,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by kernel_rfl⟩

theorem endValidAt (d : LogSite) : (endAt d).Valid := by
  cases d <;> exact ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by unfold PadIntegral.Slot; decide +kernel,
      by unfold PadIntegral.Slot; decide +kernel⟩,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by kernel_rfl⟩

theorem startValid : startFrame.Valid := startValidAt .metadata
theorem endValid : endFrame.Valid := endValidAt .metadata

namespace Endpoint

variable {e : Endpoint} {r q : RegMap} {x : PAddr} {ds : List LowerHex.Byte}
    {img : Image} {m : Memory} {st live : Bytes}

structure Ready (e : Endpoint) (r : RegMap) (st : Bytes) : Prop where
  sp : r.get 2 = e.sp
  fmt : r.get 16 = innerSP e.site
  fields : LiveFields st e.site

theorem digitsAbove (v : Valid e) (st : Bytes) (j : Nat) (hj : e.top ≤ j)
    (size : ds.length ≤ 16) : e.digits st ds j = e.saved st j := by
  have room : 16 ≤ e.top := v.buf.room
  exact LowerHex.outside _ _ (by omega) (Or.inr hj)

theorem outputAbove (v : Valid e) (st : Bytes) (q : RegMap) (j : Nat) (hj : e.top ≤ j)
    (size : ds.length ≤ 16) : e.output q st ds j = e.saved st j := by
  unfold output PadIntegral.written
  erw [PadIntegral.outside v.slots _ _ _ _ _ (Or.inr (by change e.top-24 ≤ j; omega))]
  exact digitsAbove v st j hj size

theorem keep (v : Valid e) (st : Bytes) (q : RegMap) (size : ds.length ≤ 16)
    (j : Nat) (hj : e.top+8 ≤ j) : e.output q st ds j = st j := by
  rw [outputAbove v st q j (by omega) size,saved,write,ite_eq_right (by omega)]

theorem input (v : Valid e) (start : Ready e r st)
    (out : LowerHex.Output hexLayout e.buffer r x q ds)
    (ro : ReadOnly img (Node.Cpus.memory live m)) (data : Tables img) :
    PadIntegral.Input integralLayout e.stack serial Allocation.imageBank q (e.digits st ds) m := by
  have fmt : q.get 10 = innerSP e.site := out.formatter.trans start.fmt
  have fields : LiveFields (PadIntegral.pushed e.stack q (e.digits st ds)) e.site := by
    apply start.fields.keep
    intro j hj
    have hi := v.below
    have room : 176 ≤ e.stack.top := v.slots.room
    unfold PadIntegral.pushed
    rw [Spill.outside _ _ _ _ _ (by change 104 ≤ _; omega)
      (Or.inr (by change e.top-24-0 ≤ j; omega)),digitsAbove v _ _ (by omega) out.bounds,
      saved,write,ite_eq_right (by omega)]
  refine ⟨(out.keep 2 (by decide) (by decide)).trans start.sp,out.positive,?_,?_,?_,?_,?_⟩
  · rw [fmt]
    exact ⟨by cases h : e.site <;> decide +kernel,stackWord (innerSP e.site+16) fields.flags
      (by cases h : e.site <;> decide +kernel) (by cases h : e.site <;> decide +kernel)⟩
  · rw [fmt]
    exact ⟨by cases h : e.site <;> decide +kernel,stackWord (innerSP e.site+20) fields.width
      (by cases h : e.site <;> decide +kernel) (by cases h : e.site <;> decide +kernel)⟩
  · rw [fmt]
    exact ⟨by cases h : e.site <;> decide +kernel,stackWord (innerSP e.site) fields.receiver
      (by cases h : e.site <;> decide +kernel) (by cases h : e.site <;> decide +kernel)⟩
  · rw [fmt]
    exact ⟨by cases h : e.site <;> decide +kernel,stackWord (innerSP e.site+8) fields.table
      (by cases h : e.site <;> decide +kernel) (by cases h : e.site <;> decide +kernel)⟩
  · exact ⟨by decide +kernel,data.writer.word (ReadOnly.newStack ro _)⟩

theorem returnWord (v : Valid e) (st : Bytes) (q : RegMap) (size : ds.length ≤ 16) :
    Report.Word (Node.Cpus.memory (e.output q st ds) m) (physical (e.sp+24)) 8 e.ret := by
  apply stackWord _ (off := e.top) _ v.hit v.addr
  refine Eq.trans ?_ (Node.read_write st e.top e.ret)
  apply Allocation.read_ext
  intro j _
  exact outputAbove v st q _ (by omega) size

end Endpoint

end M0.Runtime.Format.Console
