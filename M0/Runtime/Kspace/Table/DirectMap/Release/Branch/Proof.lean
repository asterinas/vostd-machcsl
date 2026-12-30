import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Spec

/-! Test the live PTE, load the parent level and prepare the two
bounds of the recursive call. The return PC is the common decrement. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

variable {b : BootConfig} {s t u v w : State} {a child : PAddr} {d i : Nat} {r : Slice} {f : Bytes}

open Pool.Transfer.Caller (andi)
open PadIntegral (branch literal move core)
open Table.Enter (ord selected)

def examined (s : State) (child : PAddr) := ((s.set 10 (Encode.encoded child 0)).set 11 1).set 11 0

theorem readRun (h : Ready b s a child r i f) :
    Early.run startPC (Memset.lend s a 4096 f) read b.ram =
      some (levelPC,Memset.lend (examined s child) a 4096 f) := by
  have good : bcond .BGEU (s.regs.get 21) (s.regs.get 23) = false := by
    rw [h.args.count,h.args.bound,bcond,Bool.not_eq_false',BitVec.ult_iff_toNat_lt]
    change (i+1) % 2^64 < 513
    have := h.index
    omega
  have loaded := Table.Enter.loaded h.region h.index s.mem f
  rw [h.slot] at loaded
  have flags := Encode.pointerFlags (child := child) rfl
  apply Instruction.link (ops := rv_ops% read) (by kernel_rfl)
  erw [branch (dest := rv_pc% KA.unlockCursor [101]) false
      (by decide +kernel) (by exact good) (by kernel_rfl),
    Segment.deref loaded (by exact h.args.cursor),andi 1 (by exact flags.1),
    branch (dest := stepPC) false (by decide +kernel) (by rfl) (by kernel_rfl),
    andi 0 (by exact flags.2),
    branch (dest := stepPC) false (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

def observed (s : State) (r : Slice) := s.set 11 r.depth.tag

theorem testRun (s : State) (r : Slice) :
    Early.run testPC (observed s r) test imageBank =
      some (lowPC,(observed s r).set 12 1) := by
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [literal 1,branch (dest := stepPC) false (by decide +kernel)
    (by exact r.depth.allowed.1) (by kernel_rfl)]
  rfl

def lower (s : State) (r : Slice) (i : Nat) :=
  s.set 12 (if (Step.lower r i).ult r.low then r.low else Step.lower r i)

theorem lowerRoute (lo : s.regs.get 18 = r.low) (here : s.regs.get 19 = Step.lower r i) :
    Route (low ++ setLow) lowPC s highPC (lower s r i) := by
  have eq : bcond .BLTU (s.regs.get 19) (s.regs.get 18) = (Step.lower r i).ult r.low :=
    by rw [lo,here]; rfl
  cases e : (Step.lower r i).ult r.low
  · apply Route.exactRun
    apply Instruction.link (ops := rv_ops% (low ++ setLow)) (by kernel_rfl)
    erw [move r.low lo,branch (dest := highPC) false (by decide +kernel)
      (by exact eq.trans e) (by kernel_rfl),move (Step.lower r i) (by exact here),RegMap.set_set_same]
    simp only [lower,e,Bool.false_eq_true,ite_false]
    rfl
  · apply Route.left
    apply Route.exactRun
    apply Instruction.link (ops := rv_ops% low) (by kernel_rfl)
    erw [move r.low lo,branch (dest := highPC) true (by decide +kernel)
      (by exact eq.trans e) (by kernel_rfl)]
    simp only [lower,e,ite_true]
    rfl

def upper (s : State) (r : Slice) (i : Nat) :=
  s.set 13 (if r.high.ult (Step.lower r (i+1)) then r.high else Step.lower r (i+1))

theorem upperRoute (stop : s.regs.get 9 = r.high)
    (following : s.regs.get 26 = Step.lower r (i+1)) :
    Route (high ++ setHigh) highPC s callPC (upper s r i) := by
  have eq : bcond .BLTU (s.regs.get 9) (s.regs.get 26) =
      r.high.ult (Step.lower r (i+1)) := by rw [stop,following]; rfl
  cases e : r.high.ult (Step.lower r (i+1))
  · apply Route.exactRun
    apply Instruction.link (ops := rv_ops% (high ++ setHigh)) (by kernel_rfl)
    erw [move r.high stop,branch (dest := callPC) false (by decide +kernel)
      (by exact eq.trans e) (by kernel_rfl),move (Step.lower r (i+1)) (by exact following),
      RegMap.set_set_same,Steps.jump callPC]
    simp only [upper,e,Bool.false_eq_true,ite_false]
    rfl
  · apply Route.left
    apply Route.exactRun
    apply Instruction.link (ops := rv_ops% high) (by kernel_rfl)
    erw [move r.high stop,branch (dest := callPC) true (by decide +kernel)
      (by exact eq.trans e) (by kernel_rfl)]
    simp only [upper,e,ite_true]
    rfl

def sent (s : State) (child base : PAddr) :=
  let t := ((s.set 10 (Encode.encoded child 0 >>> 4)).set 10 (child >>> 6)).set 10 (Slot.va child 0)
  ((t.set 11 base).set 1 (PcRel.upper jumpPC entryPC)).set 1 stepPC

theorem callRun {base : PAddr} (pte : s.regs.get 10 = Encode.encoded child 0)
    (fits : Encode.Fits child) (bias : s.regs.get 25 = Setup.metaBase)
    (mask : s.regs.get 27 = Cursor.Dfs.Start.ppnMask) (here : s.regs.get 19 = base) :
    Early.run callPC s call imageBank = some (entryPC,sent s child base) := by
  have pos : (child >>> 6) + s.regs.get 25 = Slot.va child 0 := by
    rw [bias,Slot.va,show BitVec.ofNat 64 (8*0) = 0#64 from rfl,BitVec.add_zero]
  have off : (Encode.encoded child 0 >>> 4) &&& s.regs.get 27 = child >>> 6 := by
    rw [mask]; exact Decode.offset fits
  apply Instruction.link (ops := rv_ops% call) (by kernel_rfl)
  erw [Segment.shr (Encode.encoded child 0 >>> 4)
      (by change s.regs.get 10 >>> 4 = _; rw [pte]),
    Segment.mask (child >>> 6) (by exact off),Segment.add (Slot.va child 0) (by exact pos),
    move base (by exact here),core 1 (PcRel.upper jumpPC entryPC)]
  kernel_rfl

def prepared (s : State) (child : PAddr) (r : Slice) (i : Nat) :=
  upper (lower ((observed (examined s child) r).set 12 1) r i) r i

theorem post (s : State) (child : PAddr) (r : Slice) (i : Nat) :
    Post s (sent (prepared s child r i) child (Step.lower r i)) child r i := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨ra,x,y,z,w⟩ := hk
  simp only [sent,prepared,upper,lower,observed,examined,State.set,RegMap.get,RegMap.set,
    ite_eq_right ra,ite_eq_right x,ite_eq_right y,ite_eq_right z,ite_eq_right w]

end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
