import M0.Runtime.Format.Arguments

/-! The empty second argument still dispatches through Formatter::pad.
The writer exits on length zero without loading from address one. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

def callArg (r : RegMap) (off x pc : PAddr) :=
  let s := (r.set 10 off).set 11 (logSP+0x28+off)
  (((s.set 10 x).set 12 pc).set 11 localSP).set 1 returnPC

def secondCall (r : RegMap) (v : PAddr) :=
  callArg (second r v) 16 (logSP+0x10) strPC

def strArg (r : RegMap) (v : PAddr) :=
  let s := (((secondCall r v).set 12 1).set 13 0).set 14 localSP
  let s := (((s.set 10 1).set 11 0).set 12 localSP).set 6 (strPC+12+0xf000)
  ((((s.set 13 0).set 11 1).set 10 localSP).set 12 0).set 6 (strDisplay+8-0x1000)

def stored (r : RegMap) (v : PAddr) (st : Bytes) := pushed (strArg r v) (buffer r st)
def afterEmpty (r : RegMap) (v : PAddr) := (writerRegs (strArg r v)).set 10 0

variable {img : Image} {st : Bytes} {rest : Memory} {b : BootConfig}

theorem invokeSecond (r : RegMap) (v : PAddr)
    (h : Report.Stack b (Node.Cpus.memory st rest)) :
    Early.run (KA.fmtWrite+0x46) (frame (second r v) (buffer r st) rest) invoke Allocation.imageBank =
      some (strPC,frame (secondCall r v) (formatter (buffer r st)) rest) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ptr,fn,_⟩ := h
  unfold invoke
  rw [Node.core (KA.fmtWrite+0x4a) 10 16,Node.core (KA.fmtWrite+0x4e) 11 (logSP+0x38),
      load .ld 10 11 0 (logSP+0x38) (KA.fmtWrite+0x50) (keepStack ptr (buffer_above r st)),
      load .ld 12 11 8 (logSP+0x40) (KA.fmtWrite+0x52) (keepStack fn (buffer_above r st)),
      save localSP 18 0 (KA.fmtWrite+0x54) 0x3d10,
      save localSP 9 8 (KA.fmtWrite+0x56) 0x3d18,
      save localSP 25 16 (KA.fmtWrite+0x58) 0x3d20]
  show Early.run _ _ _ _ = some _
  kernel_rfl

theorem above (st : Bytes) (j : Nat) (hj : 0x3d80 ≤ j) : formatter st j = st j := by
  unfold formatter
  rw [write,ite_eq_right (by omega),write,ite_eq_right (by omega),write,ite_eq_right (by omega)]

theorem strRun (r : RegMap) (v : PAddr)
    (h : Report.Stack b (Node.Cpus.memory st rest)) :
    Early.run strPC (frame (secondCall r v) (formatter (buffer r st)) rest) str Allocation.imageBank =
      some (padPC,frame (strArg r v) (formatter (buffer r st)) rest) := by
  obtain ⟨_,_,_,_,_,_,ptr,len,_⟩ := h
  have hi : ∀ j, 0x3d80 ≤ j → formatter (buffer r st) j = st j :=
    fun j hj => (above _ j hj).trans (buffer_above _ _ j hj)
  dsimp only [str,List.cons_append,List.nil_append]
  rw [load .ld 12 10 0 (logSP+0x10) (strPC+2) (keepStack ptr hi),
      load .ld 13 10 8 (logSP+0x18) (strPC+4) (keepStack len hi)]
  show Early.run _ _ _ _ = some _
  kernel_rfl

theorem emptyRun (r : RegMap) (v : PAddr) (st : Bytes) (rest : Memory) :
    Early.run writerPC (frame (writerRegs (strArg r v)) st rest) empty Allocation.imageBank =
      some (returnPC,frame (afterEmpty r v) st rest) := by
  refine (WriteStr.zero (r := writerRegs (strArg r v)) (Node.Cpus.memory st rest)
    Allocation.imageBank (by kernel_rfl)).trans ?_
  unfold WriteStr.target
  rw [show (writerRegs (strArg r v)).get 1 = returnPC by kernel_rfl]
  kernel_rfl

theorem emptyDisplay (r : RegMap) (v : PAddr) (data : Tables img)
    (h : Report.Stack b (Node.Cpus.memory st rest))
    (ro : ReadOnly img (Node.Cpus.memory (buffer r st) rest)) :
    Early.run (KA.fmtWrite+0x46) (frame (second r v) (buffer r st) rest)
      (invoke ++ (str ++ (padding ++ (emit ++ empty)))) Allocation.imageBank =
      some (returnPC,frame (afterEmpty r v) (stored r v st) rest) := by
  have sp : (strArg r v).get 2 = localSP := by kernel_rfl
  have fmt : (strArg r v).get 10 = localSP := by kernel_rfl
  exact chain (invokeSecond r v h) (chain (strRun r v h) (chain (padRun _ _ _ sp fmt)
    (chain (emitRun data (ReadOnly.newStack ro _) sp fmt) (emptyRun r v _ _))))

end M0.Runtime.Format.Console
