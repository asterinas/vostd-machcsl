import M0.Runtime.Metadata.Unused.Check

/-! Compute the virtual descriptor slot from the first frame. Both
bound checks read the words published before the allocator snapshot. -/
namespace M0.Runtime.Metadata.Unused
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open FrameMeta (metaSP trackedStart)
open PadIntegral (Read core branch load literal)
open Scan (Interval)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

def prepareOps (q : SegmentKind) : List Instruction :=
  let p := (preparePCAt q)
  [⟨p,p+4,.core (.simple (.auipc 15 (PcRel.hi20 p KA.minPaddr)))⟩,
   ⟨p+4,p+8,.load .ld 17 15 q.startImm⟩,
   ⟨p+8,p+10,.core (.simple (.addi 16 0 0x4))⟩,
   ⟨p+10,p+14,.core (.simple (.branch .BLTU 11 17 0xd6))⟩,
   ⟨p+14,p+18,.load .ld 17 14 q.limitImm⟩,
   ⟨p+18,p+22,.core (.simple (.branch .BGEU 11 17 0xce))⟩,
   ⟨p+22,p+24,.core (.simple (.addi 17 0 0xfff))⟩,
   ⟨p+24,p+28,.core (.simple (.slli 9 17 0x2d))⟩,
   ⟨p+28,p+32,.core (.simple (.srli 5 11 0x6))⟩,
   ⟨p+32,p+34,.core (.simple (.add 5 5 9))⟩,
   ⟨p+34,p+38,.core (.simple (.addi 6 5 0x28))⟩]

theorem prepareDecoded (q : SegmentKind) : (prepareAt q).map Site.instruction = prepareOps q := by
  cases q <;> kernel_rfl

def located (q : SegmentKind) (b : BootConfig) (a : PAddr) (s : State) : State :=
  let r := ((s.regs.set 15 (startBase q)).set 17 (trackedStart b)).set 16 4
  let r := ((r.set 17 b.limit).set 17 (-1)).set 9 Setup.metaBase
  ⟨((r.set 5 (a >>> 6)).set 5 (cursor a)).set 6 (Slot.va a 5),s.mem⟩

variable {s : State} {b : BootConfig} {x : Interval} {a : PAddr}

theorem prepareRun (q : SegmentKind) (addr : s.regs.get 11 = a) (base : s.regs.get 14 = (limitBase q))
    (pub : Track.Published (Track.region b) s.mem) (frame : Slot.Frame b a) :
    Early.run (preparePCAt q) s (prepareAt q) imageBank =
      some (Claim.entryAt q .first,located q b a s) := by
  have lower : bcond .BLTU (s.regs.get 11) (trackedStart b) = false := by
    rw [addr]
    simp [bcond,BitVec.ult_eq_decide]
    exact frame.lower
  have upper : bcond .BGEU (s.regs.get 11) b.limit = false := by
    rw [addr]
    simp [bcond,BitVec.ult_eq_decide]
    exact frame.upper
  have shift : s.regs.get 11 >>> 6 = a >>> 6 := by rw [addr]
  have neg : (-1 : PAddr) <<< 45 = Setup.metaBase := by decide +kernel
  apply Instruction.link (prepareDecoded q)
  unfold prepareOps
  erw [core 15 (startBase q),load (op := .ld) (x := trackedStart b) (lowerRead q pub),
    literal 4,branch (dest := (preparePCAt q)+0xe0) false (by cases q <;> decide +kernel) (by exact lower)
      (by cases q <;> kernel_rfl),
    load (op := .ld) (x := b.limit) (upperRead q pub) (by exact congrArg (·+q.limitImm.signExtend 64) base),
    branch (dest := (preparePCAt q)+0xe0) false (by cases q <;> decide +kernel) (by exact upper) (by cases q <;> kernel_rfl),
    literal (-1),Segment.shl Setup.metaBase (by exact neg),Segment.shr (a >>> 6) (by exact shift),
    Segment.add (cursor a),Steps.addi (Slot.va a 5)]
  cases q <;> rfl

theorem runAt (q : SegmentKind) {dst : PAddr} (h : ReadyAt dst b x s) :
    ∃ t, Early.run q.base s (sitesAt q) imageBank = some (Claim.entryAt q .first,t) ∧
      PostAt q dst b x s t := by
  let u := pushed s
  let v := u.set 13 0
  let w := checked q b v
  let y := ranged w
  have edit := pushedWrites s
  have pub : Track.Published (Track.region b) u.mem :=
    ⟨edit.keep h.published.beginAt (by decide +kernel),
      edit.keep h.published.endAt (by decide +kernel)⟩
  have frame := h.bounds.frame (a := x.lo) ⟨BitVec.le_refl _,h.nonempty⟩ h.bounds.loAligned
  have start := pushRun q h.spAt h.space
  have align := alignRun q (s := u) h.bounds h.lo h.hi
  have upper : s.regs.get 12 ≤ b.limit := by rw [h.hi]; exact h.bounds.upper
  have first := validateRun q (s := v) upper pub
  have cmp : s.regs.get 11 < s.regs.get 12 := by rw [h.lo,h.hi]; exact h.nonempty
  have page : (s.regs.get 11).toNat % 4096 = 0 := by rw [h.lo]; exact h.bounds.loAligned
  have second := rangeRun q (s := w) cmp page
  have last := prepareRun q (s := y) h.lo rfl pub frame
  exact ⟨_,Early.run_chain (Early.run_chain (Early.run_chain
    (Early.run_chain start align) first) second) last,
    saved h.space,edit,rfl,rfl,h.result,h.lo,h.hi,rfl,rfl,rfl,rfl,rfl,rfl,rfl,frame⟩

theorem run (h : Ready b x s) :
    ∃ t, Early.run entry s sites imageBank = some (Claim.entry .first,t) ∧ Post b x s t :=
  runAt .early h

end M0.Runtime.Metadata.Unused
