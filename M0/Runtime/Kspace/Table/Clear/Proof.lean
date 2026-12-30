import M0.Runtime.Kspace.Table.Clear.Spec
import M0.Runtime.Kspace.Pool.Finish.Callback
import M0.Runtime.Allocation.Memset.Link
import M0.Runtime.Metadata.Steps

/-! The descriptor is divided by 64 to obtain the page number.
The shift and bias used by this code implement the same conversion
as the free-list destructor. No page-table entry is assumed zero. -/
namespace M0.Runtime.Kspace.Table.Clear
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (Read core literal load branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {bank : RamBank} {b : BootConfig} {s t : State} {a sp : PAddr}

theorem Args.prepare {high : Bool} (args : Args s a sp) (p : Plan b high)
    (page : Page b a) : Prepared b.ram s a sp :=
  ⟨args,.page p page,page.aligned⟩

theorem Args.ofFrame (args : Args s a sp) (valid : b.Valid) (frame : Slot.Frame b a)
    (low : b.ram.base ≤ a.toNat) (bound : a.toNat + 4096 ≤ linearLimit) :
    Prepared b.ram s a sp := by
  have high : a.toNat < b.limit.toNat := frame.upper
  rw [(FrameMeta.endpoints valid).2] at high
  have aligned := frame.aligned
  have base := valid.basePage
  have size := valid.sizePage
  have top : a.toNat + 4096 ≤ b.ram.limit := by unfold RamBank.limit at *; omega
  exact ⟨args,⟨⟨low,top⟩,bound,by omega,by decide,by decide⟩,aligned⟩

theorem address (aligned : a.toNat % 4096 = 0) :
    ((Slot.va a 0 >>> 6) <<< 12) + delta = direct a := by
  have slot : Slot.va a 0 = Unused.cursor a := BitVec.add_zero _
  rw [slot,BitVec.add_comm]
  change Pool.Finish.Drop.bias + Pool.Finish.Drop.offset a = _
  rw [Pool.Finish.Drop.lo aligned,BitVec.add_comm]
  rfl

def called (s : State) (a : PAddr) : State :=
  let u := ((s.set 10 0).set 8 (Slot.va a 0)).set 18 15
  let u := (u.set 10 (Slot.va a 0 >>> 6)).set 18 delta
  let u := (u.set 10 ((Slot.va a 0 >>> 6) <<< 12)).set 10 (direct a)
  let u := (u.set 12 4096).set 11 0
  (u.set 1 (PcRel.upper callPC KA.memset)).set 1 exitPC

theorem call (args : Args s a sp) (aligned : a.toNat % 4096 = 0) :
    Early.run entry s sites imageBank = some (KA.memset,called s a) := by
  apply Instruction.link (ops := rv_ops% sites) (by kernel_rfl)
  erw [load (op := .lbu) args.tag (by change s.regs.get 2 + 8 = _; rw [args.stack]),
    branch (dest := errorPC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
    load (op := .ld) args.slot (by change s.regs.get 2 + 16 = _; rw [args.stack]),
    literal 15,Segment.shr (Slot.va a 0 >>> 6),Segment.shl delta,
    Segment.shl ((Slot.va a 0 >>> 6) <<< 12),Segment.add (direct a) (by exact address aligned),
    core 12 4096,literal 0,core 1 (PcRel.upper callPC KA.memset)]
  kernel_rfl

theorem arguments (s : State) (a : PAddr) : Memset.Args (called s a).regs a exitPC 4096 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem registers (out : Memset.Preserves (called s a).regs t.regs) : Registers s t a := by
  refine ⟨out 1 (by decide),out 8 (by decide),out 18 (by decide),out 10 (by decide),?_⟩
  intro k hk
  have ok : ∀ i : BitVec 5, i ∉ [1,8,10,11,12,13,14,15,16,18] → i < 12 ∨ 16 < i := by
    decide +kernel
  rw [out k (ok k hk)]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨r1,r8,r10,r11,r12,_,_,_,_,r18⟩ := hk
  simp only [called,State.set,RegMap.get,RegMap.set,ite_eq_right r1,ite_eq_right r8,
    ite_eq_right r10,ite_eq_right r11,ite_eq_right r12,ite_eq_right r18]

theorem execute (ready : Ready bank s a sp) :
    ∃ t, Memset.Trace bank KA.memset (called s a) 519 exitPC t ∧ Post s t a := by
  obtain ⟨t,path,out,clear⟩ := Memset.run ready.region (arguments s a)
    (by decide +kernel) ready.space
  exact ⟨t,path,registers out,clear.toWrites,clear.zero⟩

end M0.Runtime.Kspace.Table.Clear
