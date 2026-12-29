import M0.Code.Advance
import M0.Runtime.Metadata.ResumeScan.Entry
import M0.Runtime.Metadata.Scan.Emit

/-! Only the left result falls through to this pair of loads. Its
side index is one, hence the computed address is precisely the
second saved interval. After the loads s7 is two on both branches. -/
namespace M0.Runtime.Metadata.ResumeScan
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Scan
open FrameMeta (metaSP)
open PadIntegral (load literal branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

def fetchOps : List Instruction :=
  let p := pendingPC
  [⟨p,p+4,.core (.simple (.slli 11 23 0x4))⟩,
   ⟨p+4,p+8,.core (.simple (.add 12 19 11))⟩,
   ⟨p+8,p+10,.load .ld 11 12 0x0⟩,
   ⟨p+10,p+12,.load .ld 12 12 0x8⟩,
   ⟨p+12,p+14,.core (.simple (.addi 23 23 0x1))⟩,
   ⟨p+14,p+18,.core (.simple (.branch .BLTU 11 12 0x112))⟩]

theorem fetchDecoded : fetch.map Site.instruction = fetchOps := by kernel_rfl

def missOps : List Instruction :=
  let p := rv_next% pendingPC [6]
  [⟨p,p+2,.core (.simple (.addi 11 0 0x2))⟩,
   ⟨p+2,p+6,.core (.simple (.branch .BEQ 23 11 0x2e))⟩]

theorem missDecoded : miss.map Site.instruction = missOps := by kernel_rfl

def fetched (m : Model) (k : Pool) (s : State) : State :=
  let r := (s.regs.set 11 16).set 12 (metaSP+128)
  ⟨((r.set 11 (m.right k).lo).set 12 (m.right k).hi).set 23 2,s.mem⟩

def skipped (m : Model) (k : Pool) (s : State) := (fetched m k s).set 11 2

variable {m : Model} {s : State} {k : Pool}

theorem fetchRun (h : Dispatched m ⟨k,.left⟩ s) :
    Early.run pendingPC s fetch imageBank =
      some (if (m.right k).nonempty then reloadPC else (rv_next% pendingPC [6]),fetched m k s) := by
  have shift : s.regs.get 23 <<< 4 = 16 := by rw [h.side]; rfl
  have start : s.regs.get 19 + 16 = metaSP+128 := by rw [h.buffer]; rfl
  have inc : s.regs.get 23 + 1 = 2 := by rw [h.side]; rfl
  have cond : bcond .BLTU (m.right k).lo (m.right k).hi = (m.right k).nonempty := rfl
  apply Instruction.link fetchDecoded
  unfold fetchOps
  erw [Borrow.Segment.shl 16 (by exact shift),Borrow.Segment.add (metaSP+128) (by exact start),
    load (op := .ld) (x := (m.right k).lo) h.pending.start,
    load (op := .ld) (x := (m.right k).hi) h.pending.stop,
    Steps.addi 2 (by exact inc),branch (dest := reloadPC) (m.right k).nonempty
      (by decide +kernel) (by exact cond) (by kernel_rfl)]
  rfl

theorem missRun (m : Model) (k : Pool) (s : State) :
    Early.run (rv_next% pendingPC [6]) (fetched m k s) miss imageBank =
      some (freshPC,skipped m k s) := by
  apply Instruction.link missDecoded
  unfold missOps
  erw [literal 2,branch (dest := freshPC) true (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

theorem missing (h : Dispatched m ⟨k,.left⟩ s) (empty : ¬(m.right k).nonempty = true) :
    Route (fetch ++ miss) pendingPC s freshPC (skipped m k s) ∧
    Progress s (skipped m k s) ∧ Cursor m k (skipped m k s) := by
  have read := fetchRun h
  rw [ite_eq_right empty] at read
  exact ⟨(Route.exactRun read).append (.exactRun (missRun m k s)),⟨.refl ..,rfl,rfl,rfl⟩,
    ⟨h.sp,h.pools,h.buffer,h.cap,h.first,h.last⟩,h.base,h.stop,h.offset,h.ptr,h.somePiece⟩

theorem found (h : Dispatched m ⟨k,.left⟩ s) (inputs : Inputs m s.mem)
    (hit : (m.right k).nonempty = true) :
    ∃ t, Route (fetch ++ retain ++ Scan.call) pendingPC s Claim.fromUnused t ∧
      Progress s t ∧ Called m ⟨k,.right⟩ t := by
  have read := fetchRun h
  rw [ite_eq_left hit] at read
  let u := fetched m k s
  let v := retained u (s.regs.get 27) (s.regs.get 13) (s.regs.get 10)
  have save : Early.run reloadPC u retain imageBank = some (callPC,v) :=
    Instruction.link retainDecoded (retainStep (s := u) inputs.space h.sp rfl rfl rfl)
  obtain ⟨edit,pending⟩ := retainPost (s.regs.get 27) h.pending
  have prepared : Prepared m ⟨k,.right⟩ v :=
    ⟨⟨h.sp,h.pools,h.buffer,h.cap,h.first,h.last⟩,h.offset,rfl,rfl,rfl,hit,pending⟩
  obtain ⟨last,done⟩ := callPost prepared
  have step : Progress s v := ⟨edit,rfl,rfl,rfl⟩
  exact ⟨_,((Route.exactRun read).append (.exactRun save)).append (.exactRun (callRun prepared)),
    step.trans last,done⟩

end M0.Runtime.Metadata.ResumeScan
