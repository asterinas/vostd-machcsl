import M0.Code.Advance
import M0.Runtime.Metadata.Scan.Frame

/-! Enter the difference iterator and reload both descriptor bounds.
The dirty value of s7 on the first visit is masked by the fresh flag. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open FrameMeta (metaSP)
open PadIntegral (load literal branch)
open Steps (addi alu)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def seedOps : List Instruction :=
  let p := entry
  [⟨p,p+2,.core (.simple (.addi 10 2 0x58))⟩,
   ⟨p+2,p+6,.core (.simple (.addi 18 2 0x38))⟩,
   ⟨p+6,p+8,.core (.simple (.addi 12 2 0x28))⟩,
   ⟨p+8,p+10,.store .sd 2 0 0x90⟩,
   ⟨p+10,p+12,.store .sd 2 18 0xc8⟩,
   ⟨p+12,p+14,.store .sd 2 10 0xd0⟩,
   ⟨p+14,p+16,.store .sd 2 12 0xd8⟩,
   ⟨p+16,p+20,.core (.simple (.addi 19 2 0x70))⟩,
   ⟨p+20,p+24,.core (.simple (.addi 20 0 0x20))⟩,
   ⟨p+24,p+26,.core (.simple (.addi 21 0 0xff0))⟩,
   ⟨p+26,p+28,.core (.simple (.addi 22 0 0xfe0))⟩,
   ⟨p+28,p+32,.core (.simple (.addi 27 2 0x38))⟩]

theorem seedDecoded : seed.map Site.instruction = seedOps := by kernel_rfl

def headerOps : List Instruction :=
  let p := headerPC
  [⟨p,p+2,.load .ld 26 2 0x28⟩,
   ⟨p+2,p+4,.load .ld 25 2 0x30⟩,
   ⟨p+4,p+8,.core (.simple (.add 14 18 24))⟩,
   ⟨p+8,p+12,.core (.simple (.addi 12 23 0xffe))⟩,
   ⟨p+12,p+16,.alu 12 (.sltu 0 12)⟩,
   ⟨p+16,p+18,.core (.simple (.and 11 11 12))⟩,
   ⟨p+18,p+22,.core (.simple (.branch .BGEU 26 25 0x2a))⟩,
   ⟨p+22,p+24,.core (.simple (.branch .BEQ 11 0 0x44))⟩]

theorem headerDecoded : header.map Site.instruction = headerOps := by kernel_rfl

def initial : Stores :=
  [(metaSP+144,0),(metaSP+200,metaSP+56),(metaSP+208,metaSP+88),(metaSP+216,metaSP+40)]

def seeded (s : State) : State :=
  let r := ((s.regs.set 10 (metaSP+88)).set 18 (metaSP+56)).set 12 (metaSP+40)
  let t := (((r.set 19 (metaSP+112)).set 20 32).set 21 (-16)).set 22 (-32)
  ⟨t.set 27 (metaSP+56),install s.mem initial⟩

def pendingFlag (r : RegMap) : PAddr :=
  if (0 : PAddr).ult (r.get 23 + (-2)) then 1 else 0

def gate (r : RegMap) := r.get 11 &&& pendingFlag r

def indexed (m : Model) (s : State) : State :=
  let r := ((s.regs.set 26 m.d.base).set 25 m.d.stop).set 14 (metaSP+56+s.regs.get 24)
  ⟨((r.set 12 (r.get 23 + (-2))).set 12 (pendingFlag s.regs)).set 11 (gate s.regs),s.mem⟩

def dispatch (r : RegMap) : PAddr := if gate r == 0 then freshPC else (rv_next% headerPC [8])

variable {m : Model} {s : State}

theorem seedRun (h : Ready m s) :
    Early.run entry s seed imageBank = some (headerPC,seeded s) := by
  have slots := StackStores.ready initial h.space
  unfold initial at slots
  apply Instruction.link seedDecoded
  unfold seedOps
  erw [addi (metaSP+88) (congrArg (·+88) h.sp),addi (metaSP+56) (congrArg (·+56) h.sp),
    addi (metaSP+40) (congrArg (·+40) h.sp),
    Segment.save slots (congrArg (·+144) h.sp),
    Segment.save slots.tail (congrArg (·+200) h.sp),
    Segment.save slots.tail.tail (congrArg (·+208) h.sp),
    Segment.save slots.tail.tail.tail (congrArg (·+216) h.sp),
    addi (metaSP+112) (congrArg (·+112) h.sp),literal 32,literal (-16),literal (-32),
    addi (metaSP+56) (congrArg (·+56) h.sp)]
  rfl

theorem headerRun (h : Inputs m s.mem) (r : Constants s.regs) :
    Early.run headerPC s header imageBank = some (dispatch s.regs,indexed m s) := by
  have ordered : bcond .BGEU m.d.base m.d.stop = false := by
    simp [bcond,BitVec.ult_eq_decide]
    exact h.ordered
  have ptr : s.regs.get 18 + s.regs.get 24 = metaSP+56+s.regs.get 24 := by rw [r.pools]
  apply Instruction.link headerDecoded
  unfold headerOps
  erw [load (op := .ld) (x := m.d.base) h.bounds.first (congrArg (·+40) r.sp),
    load (op := .ld) (x := m.d.stop) h.bounds.last (congrArg (·+48) r.sp),
    Segment.add (metaSP+56+s.regs.get 24) (by exact ptr),
    addi (s.regs.get 23 + (-2)),alu (pendingFlag s.regs) (by kernel_rfl)]
  let a := ((s.regs.set 26 (Load.ld.extend m.d.base)).set 25 (Load.ld.extend m.d.stop)).set 14
    (metaSP+56+s.regs.get 24)
  let b := (a.set 12 (s.regs.get 23 + (-2))).set 12 (pendingFlag s.regs)
  have hi : b.get 11 = s.regs.get 11 := rfl
  have lo : b.get 12 = pendingFlag s.regs := by simp [b,RegMap.get]
  have mask : b.get 11 &&& b.get 12 = gate s.regs := by rw [hi,lo]; rfl
  have taken : bcond .BEQ ((b.set 11 (gate s.regs)).get 11)
      ((b.set 11 (gate s.regs)).get 0) = (gate s.regs == 0) := by
    simp [bcond,RegMap.get,RegMap.set]
  erw [Segment.mask (r := b) (rs := 11) (rt := 12) (gate s.regs) mask,
    branch (dest := (rv_next% headerPC [21])) false (by decide +kernel) (by exact ordered) (by kernel_rfl),
    branch (dest := freshPC) (gate s.regs == 0) (by decide +kernel) (by exact taken) (by kernel_rfl)]
  rfl

theorem indexedProgress (m : Model) (s : State) : Progress s (indexed m s) :=
  ⟨.refl ..,rfl,rfl,rfl⟩

theorem indexedConstants (m : Model) (h : Constants s.regs) :
    Constants (indexed m s).regs :=
  ⟨h.sp,h.pools,h.buffer,h.cap,h.first,h.last⟩

theorem indexedHeader {k : Pool} (m : Model) (h : Constants s.regs)
    (offset : s.regs.get 24 = k.offset) : Header m k (indexed m s) :=
  ⟨indexedConstants m h,rfl,rfl,offset,congrArg (metaSP+56+·) offset⟩

theorem enter (h : Ready m s) :
    ∃ t, Route (seed ++ header) entry s freshPC t ∧ Progress s t ∧ Header m .low t := by
  have regs : Constants (seeded s).regs := ⟨h.sp,rfl,rfl,rfl,rfl,rfl⟩
  have step : Progress s (seeded s) :=
    ⟨StackStores.footprint s.mem initial scratch 112,rfl,rfl,rfl⟩
  have skip : dispatch (seeded s).regs = freshPC := by
    have clear : (seeded s).regs.get 11 = 0 := h.fresh
    unfold dispatch gate
    rw [clear]
    simp
  have head := headerRun (s := seeded s) (h.toInputs.keep step.edit) regs
  rw [skip] at head
  exact ⟨_,(Route.exactRun (seedRun h)).append (.exactRun head),
    step.trans (indexedProgress ..),indexedHeader m regs h.offset⟩

end M0.Runtime.Metadata.Scan
