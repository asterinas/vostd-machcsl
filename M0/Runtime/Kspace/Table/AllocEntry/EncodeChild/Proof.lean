import M0.Runtime.Kspace.Table.AllocEntry.EncodeChild.Pack
import M0.Runtime.Kspace.Table.AllocEntry.Read

/-! Derive the from_repr contract from the actual halfword store.
The two byte loads require span separation, supplied by ownership
of the stack, and the spill frame lies below both input words. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.EncodeChild
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Claimed (dest)
open Pool.Transfer (Slots)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t : State} {a : PAddr} {d : Nat} {l : BitVec 8} {b : BootConfig}

theorem layout (room : Room d) (lo : 16 ≤ d) : Encode.Frame (Stack.addr d) 8 := by
  have upper := room.upper
  have al := room.aligned
  have first := Slots.slot (d-16) (by omega) (by omega)
  have second := Slots.slot (d-16+8) (by omega) (by omega)
  have dst := Claimed.stackOK room
  rw [← Stack.plus] at second
  have ptr : Stack.addr d + (-16) = Stack.addr (d-16) := Stack.minus lo
  unfold Encode.Frame
  dsimp only
  rw [ptr]
  refine ⟨first.1.1,second.1.1,first.1.2,second.1.2,?_,Or.inl ?_,Or.inl ?_,Or.inl ?_⟩
  · exact second.2.trans (by rw [first.2]; omega)
  · change (physical (Stack.addr (d-16) + BitVec.ofNat 64 8)).toNat + 8 ≤
      (physical (dest d)).toNat
    rw [second.2,dst.start]; omega
  · change (physical (Stack.addr (d-16) + BitVec.ofNat 64 8)).toNat + 8 ≤
      (physical (dest d+1)).toNat
    rw [second.2,dst.secondPos,dst.start]; omega
  change (physical (Stack.addr (d-16) + BitVec.ofNat 64 8)).toNat + 8 ≤
    (physical (dest d+8)).toNat
  rw [second.2,dst.last,dst.start]; omega

theorem stack (h : Input b s a d l) : (packed s a d l).regs.get 2 = Stack.addr d := h.stack

theorem post (h : Input b s a d l) (out : Encode.Result (packed s a d l) t a 0) :
    Post s t a d := by
  have table : t.regs.get 18 = Slot.va a 0 := out.keep 18 (by decide) (by decide) (by decide)
  refine ⟨out.stack.trans (stack h),table,out.out,?_,_,(stores h).2.2,?_⟩
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
    obtain ⟨h1,h10,h11,h12,h18⟩ := hk
    rw [out.keep k h10 h11 h12]
    simp only [packed,loaded,saved,State.set,RegMap.get,RegMap.set,ite_eq_right h1,
      ite_eq_right h10,ite_eq_right h11,ite_eq_right h18]
  have write := out.writes
  have ptr : Stack.addr d + (-16) = Stack.addr (d-16) := Stack.minus h.lower
  rw [Encode.slot,Encode.localSP,stack h,ptr] at write
  exact write

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem ready (h : Input b s a d l) :
    owns (GF := GF) (packed s a d l).mem ⊢ ⌜Encode.Ready (packed s a d l) a 0⌝ := by
  have dst := Claimed.stackOK h.room
  obtain ⟨word,page,write⟩ := stores h
  have ptr : (packed s a d l).regs.get 10 = (packed s a d l).regs.get 2 + 8 := by
    rw [stack h]; rfl
  have space : Walk.StackSpace (packed s a d l).mem := fun hit => write.has (h.space hit)
  iintro Hm
  ihave %tag := Segment.subword (p := physical (dest d)) (i := 0) word rfl (by decide) $$ Hm
  ihave %flags := Segment.subword (i := 1) word dst.secondPos (by decide) $$ Hm
  ipureintro
  apply Encode.readyAt _ _ _ ptr space (stack h) h.fits.guard (layout h.room h.lower)
  · exact ⟨dst.tag,tag⟩
  · exact ⟨dst.err,flags⟩
  exact ⟨dst.ptr.1,page⟩

end M0.Runtime.Kspace.Table.AllocEntry.EncodeChild
