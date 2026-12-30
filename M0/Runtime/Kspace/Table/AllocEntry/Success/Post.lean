import M0.Runtime.Kspace.Table.AllocEntry.Success.Prepare
import M0.Runtime.Kspace.Table.AllocEntry.Install.Link
import M0.Runtime.Kspace.Table.AllocEntry.Return

/-! Restore the parent frame from its nine spill slots. The descriptor
counter and entry copy are the only extra writes after from_repr,
and the child lock remains owned on return. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Success
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t v w u : State} {root a : PAddr} {d i : Nat}
    {l : BitVec 8} {n : BitVec 16}

theorem restorable (p : Plan b) (h : Input b s t root a d i l n) (packed : Packed b t w a d l)
    (installed : Install.Post b w u root d (Encode.encoded a 0) n) : Restorable s.regs u d := by
  have r := h.request.room
  refine ⟨h.caller,(installed.keep 2 (by decide)).trans
    ((packed.keeps 2 (by decide)).trans h.request.stack),?_,?_⟩
  · obtain ⟨_,copy,count⟩ := installed.writes
    have saved := (packed.preserved p h).saved r h.saved
    intro x hx
    obtain ⟨_,hi⟩ := spillBounds r hx
    have high := h.parent.afterDataAt p 0 (by decide)
    have limit := stackBound r
    obtain ⟨a₁,a₂,a₃⟩ := between
    refine ⟨(saved x hx).1,count.keep (copy.keep (saved x hx).2 (.inr ?_)) (.inr ?_)⟩
    · rw [Install.copyAt,r.frame.second]; omega
    omega
  intro k hk
  have check : ∀ j ∈ ([3,24,25,26,27] : List (BitVec 5)),
      j ∉ [10,11,12] ∧ j ∈ [2,3,8,20,24,25,26,27] := by decide +kernel
  obtain ⟨keep,frame⟩ := check k hk
  exact (installed.keep k keep).trans ((packed.keeps k frame).trans (h.upper k hk))

theorem effect (p : Plan b) (h : Input b s t root a d i l n) (packed : Packed b t w a d l)
    (installed : Install.Post b w u root d (Encode.encoded a 0) n) :
    Effect b root a d t.mem u.mem := by
  have preserved := packed.preserved p h
  obtain ⟨_,fresh,encoded⟩ := packed.trace
  obtain ⟨_,_,claim,lock,_⟩ := fresh.trace
  obtain ⟨_,descriptor,scratch⟩ := claim.writes
  obtain ⟨_,args,save⟩ := encoded.writes
  obtain ⟨_,copy,count⟩ := installed.writes
  have r := h.request.room
  have pos := Table.Claim.position p h.request.frame 7
  have flag := Table.Claim.flagPos p h.request.frame
  have high := h.request.frame.afterDataAt p 7 (by decide)
  obtain ⟨b₁,b₂,b₃⟩ := between
  have scratchLow := Success.scratch r
  have saveLow := encoder r h.lower
  have copyLow := Success.copy r
  have below := r.below
  have sep := slotsApart p h.parent h.request.frame h.distinct
  have levelAt : (Slot.pa b root 0 + 3).toNat = (Slot.pa b root 0).toNat + 3 :=
    Slot.fieldNat (i := 3) (h.parent.paAligned p 0 (by decide)) (by decide)
  have childHigh := h.request.frame.afterDataAt p 0 (by decide)
  have rootHigh := h.parent.afterDataAt p 0 (by decide)
  have level := preserved.keep h.parentLevel (.inr (.inl ⟨by omega,by omega⟩))
  have data := lock.writes.keep claim.data (.inr (by omega))
  have after := args.keep data (.inl (by omega))
  have moved := save.keep after (.inl (by omega))
  have written := copy.keep moved (.inl (by omega))
  refine ⟨?_,⟨l,count.keep (copy.keep level (.inl (by omega))) (.inl (by omega)),
    count.keep written (by unfold apart at sep ⊢; omega),
    count.has (copy.has (save.has (args.has (lock.writes.has claim.lock))))⟩,
    _,_,_,_,_,_,descriptor,scratch,lock.writes,args,save,copy,count⟩
  have unlocked := lock.writes.keep claim.unlinked (.inl (by omega))
  have words := args.keep unlocked (.inl (by omega))
  have moved := save.keep words (.inl (by omega))
  have installed := copy.keep moved (.inl (by omega))
  exact count.keep installed (by unfold apart at sep ⊢; omega)

theorem post (p : Plan b) (h : Input b s t root a d i l n) (packed : Packed b t w a d l)
    (installed : Install.Post b w u root d (Encode.encoded a 0) n) :
    Returned b s (returned s.regs u) root a d n := by
  have prior := packed.preserved p h
  have restore := restorable p h packed installed
  obtain ⟨_,write,inc⟩ := installed.writes
  have shape := (prior.toShape.trans write.toShape).trans inc.toShape
  obtain ⟨_,fresh,encoded⟩ := packed.trace
  obtain ⟨_,_,_,locked,_⟩ := fresh.trace
  have tag : u.regs.get 9 = 1 := (installed.keep 9 (by decide)).trans
    ((encoded.keeps 9 (by decide)).trans locked.one)
  have value : u.regs.get 18 = Slot.va a 0 := (installed.keep 18 (by decide)).trans
    encoded.descriptor
  have flag := Table.Claim.flagSpace p h.request.frame (h.request.free.has 0)
  refine ⟨tag,value,restored restore,h.request.frame,h.distinct,
    Segment.narrow (shape.has flag) (by decide),installed.count,installed.frame,
    fun hit => shape.has (h.request.space hit),h.shape.trans shape,?_⟩
  intro q width val word ok
  have sep := effectApart p h.parent h.request.room ok
  have old := prior.keep (h.keep word ok) (heldOfProtected h.request.room ok)
  exact inc.keep (write.keep old sep.1) sep.2

end M0.Runtime.Kspace.Table.AllocEntry.Success
