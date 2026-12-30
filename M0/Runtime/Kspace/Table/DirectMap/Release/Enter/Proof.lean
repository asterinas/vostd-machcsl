import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Inspect
import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Range
import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Index

/-! Initialize the reverse walk. No memory is touched after the
prologue spill and descriptor load. The active traversal range and
the original caller's saved registers are available at the scan. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t : State} {a : PAddr} {d : Nat} {r : Slice}

open Table.Enter (ord)

def bounded (s : State) (r : Slice) :=
  let t := (s.set 26 (r.depth.word * ord r.stop + r.base)).set 10 (BitVec.ofInt 64 (-1048576))
  let t := (t.set 19 (r.depth.word * ord (r.stop-1) + r.base)).set 25 (-1)
  (t.set 27 Cursor.Dfs.Start.ppnMask).set 25 Setup.metaBase

def entered (s : State) (a : PAddr) (r : Slice) :=
  bounded (located (indexed s a r) a r.stop) r

def result (s : State) (a : PAddr) (d : Nat) (r : Slice) :=
  entered (rounded (divided (shifted s d a r) r) r) a r

theorem limitsRun (upper : s.regs.get 26 = r.depth.word * ord r.stop)
    (lower : s.regs.get 19 = r.depth.word * ord (r.stop-1)) (base : s.regs.get 11 = r.base) :
    Early.run limitPC s limits imageBank = some (startPC,bounded s r) := by
  have hi : s.regs.get 26 + s.regs.get 11 = r.depth.word * ord r.stop + r.base := by
    rw [upper,base]
  have lo : s.regs.get 19 + s.regs.get 11 = r.depth.word * ord (r.stop-1) + r.base := by
    rw [lower,base]
  apply Instruction.link (ops := rv_ops% limits) (by kernel_rfl)
  erw [Segment.add (r.depth.word * ord r.stop + r.base) (by exact hi),
    PadIntegral.core 10 (BitVec.ofInt 64 (-1048576)),
    Segment.add (r.depth.word * ord (r.stop-1) + r.base) (by exact lo),PadIntegral.literal (-1),
    Segment.shr Cursor.Dfs.Start.ppnMask,
    PadIntegral.core 25 Setup.metaBase,
    Steps.jump startPC]
  rfl

theorem enterRun (valid : r.Valid) (aligned : a.toNat % 4096 = 0)
    (node : s.regs.get 8 = Slot.va a 0) (stride : s.regs.get 20 = r.depth.word)
    (stop : s.regs.get 21 = ord r.stop) (base : s.regs.get 11 = r.base) :
    Early.run indexPC s enterSites imageBank = some (startPC,entered s a r) := by
  have positive := Nat.lt_of_le_of_lt (Nat.zero_le _) (Slice.indices valid).1
  have idx := indexRun valid node stride stop
  have addr := locateRun (s := indexed s a r) aligned positive rfl rfl
  have last := limitsRun (s := located (indexed s a r) a r.stop) (r := r) rfl rfl base
  exact Early.run_chain (Early.run_chain idx addr) last

theorem afterRun (h : Ready b s a d r) :
    Early.run offsetPC (shifted s d a r) after imageBank = some (startPC,result s a d r) := by
  have bounds := rangeRun (s := shifted s d a r) h.valid rfl h.base rfl rfl rfl
  have setup := enterRun (s := rounded (divided (shifted s d a r) r) r) h.valid h.frame.aligned
    rfl rfl rfl h.base
  exact Early.run_chain bounds setup

theorem post (h : Ready b s a d r) (p : Plan b) : Post b s (result s a d r) a d r := by
  have edit := h.room.pushEdit s
  have save : Callee.Frame.Saved bytes (sp d) s.regs (pushed s d).mem :=
    Callee.Frame.saved h.space h.room.layout
  dsimp only [result,entered,bounded,located,indexed,rounded,divided,shifted,tested,
    ranked,loaded,State.set]
  refine ⟨?_,?_,?_,save,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    levelAfter h p,fun ok => edit.has (h.space ok),edit⟩
  all_goals rfl

end M0.Runtime.Kspace.Table.DirectMap.Release.Enter
