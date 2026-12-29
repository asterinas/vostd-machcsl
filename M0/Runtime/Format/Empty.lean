import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.Format.Arguments

/-! The empty second argument still dispatches through Formatter::pad.
The writer exits on length zero without loading from address one. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

def callArg (r : RegMap) (off x pc : PAddr) (d : LogFrame := .metadata) :=
  let s := (r.set 10 off).set 11 (d.caller+0x28+off)
  (((s.set 10 x).set 12 pc).set 11 (localSP d)).set 1 returnPC

def secondCall (r : RegMap) (v : PAddr) (d : LogFrame := .metadata) :=
  callArg (second r v d) 16 (d.caller+0x10) strPC d

def strArg (r : RegMap) (v : PAddr) (d : LogFrame := .metadata) :=
  let s := (((secondCall r v d).set 12 1).set 13 0).set 14 (localSP d)
  let s := (((s.set 10 1).set 11 0).set 12 (localSP d)).set 6 (PcRel.upper (rv_next% strPC [6]) strDisplay)
  ((((s.set 13 0).set 11 1).set 10 (localSP d)).set 12 0).set 6 (PcRel.upper (rv_next% strDisplay [4]) padPC)

def stored (r : RegMap) (v : PAddr) (st : Bytes) (d : LogFrame := .metadata) := pushed (strArg r v d) (buffer r st d) d
def afterEmpty (r : RegMap) (v : PAddr) (d : LogFrame := .metadata) := (writerRegs (strArg r v d) d).set 10 0

/-- Address of the two-word fmt::Arguments stored by the caller. -/
def payload : LogFrame → PAddr
  | .metadata => metaSP+0x68
  | .allocator => KernelInit.linked.second + FrameAllocator.Take.frameShift + 0x190
  | .kspace => KernelInit.linked.second + Kspace.Record.frameShift + 0xe0

def payloadOff (d : LogFrame) := (physical (payload d)).toNat - initStackPA.toNat

structure LogArgs (d : LogFrame) (m : Memory) : Prop extends LevelArgs d m where
  present : Report.Word m (physical (d.caller+16)) 8 1
  empty : Report.Word m (physical (d.caller+24)) 8 0
  payloadPtr : Report.Word m (physical (d.caller+32)) 8 (payload d)
  second : Report.Word m (physical (d.caller+56)) 8 (d.caller+16)
  nameFmt : Report.Word m (physical (d.caller+64)) 8 strPC
  third : Report.Word m (physical (d.caller+72)) 8 (d.caller+32)
  dataFmt : Report.Word m (physical (d.caller+80)) 8 nestedPC

theorem LogArgs.report {b : BootConfig} {m : Memory} (h : Report.Stack b m) :
    LogArgs .metadata m := by
  obtain ⟨_,_,_,_,_,level,present,zero,ptr,first,fmt,second,name,third,data,_⟩ := h
  exact ⟨⟨level,first,fmt⟩,present,zero,ptr,second,name,third,data⟩

variable {img : Image} {st : Bytes} {rest : Memory} {b : BootConfig}

theorem invokeSecond (d : LogFrame) (r : RegMap) (v : PAddr)
    (h : LogArgs d (Node.Cpus.memory st rest)) :
    Early.run (rv_pc% KA.fmtWrite [26]) (frame (second r v d) (buffer r st d) rest) invoke Allocation.imageBank =
      some (strPC,frame (secondCall r v d) (formatter (buffer r st d) d) rest) := by
  have ptr := h.second
  have fn := h.nameFmt
  unfold invoke
  rw [Node.core (rv_pc% KA.fmtWrite [27]) 10 16,Node.core (rv_pc% KA.fmtWrite [28]) 11 (d.caller+0x38) (ok := by intro; cases d <;> kernel_rfl),
      load .ld 10 11 0 (d.caller+0x38) (rv_pc% KA.fmtWrite [29]) (keepStackAt d ptr (buffer_above d r st)),
      load .ld 12 11 8 (d.caller+0x40) (rv_pc% KA.fmtWrite [30]) (keepStackAt d fn (buffer_above d r st)),
      save (localSP d) 18 0 (rv_pc% KA.fmtWrite [31]) (d.top - 0x70),
      save (localSP d) 9 8 (rv_pc% KA.fmtWrite [32]) (d.top - 0x68),
      save (localSP d) 25 16 (rv_pc% KA.fmtWrite [33]) (d.top - 0x60)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

theorem above (d : LogFrame) (st : Bytes) (j : Nat) (hj : d.top ≤ j) : formatter st d j = st j := by
  have ample : 112 ≤ d.top := by cases d <;> decide +kernel
  unfold formatter
  rw [write,ite_eq_right (by omega),write,ite_eq_right (by omega),write,ite_eq_right (by omega)]

theorem strRun (d : LogFrame) (r : RegMap) (v : PAddr)
    (h : LogArgs d (Node.Cpus.memory st rest)) :
    Early.run strPC (frame (secondCall r v d) (formatter (buffer r st d) d) rest) str Allocation.imageBank =
      some (padPC,frame (strArg r v d) (formatter (buffer r st d) d) rest) := by
  have ptr := h.present
  have len := h.empty
  have hi : ∀ j, d.top ≤ j → formatter (buffer r st d) d j = st j :=
    fun j hj => (above d _ j hj).trans (buffer_above d _ _ j hj)
  dsimp only [str,List.cons_append,List.nil_append]
  rw [load .ld 12 10 0 (d.caller+0x10) (rv_next% strPC [1]) (keepStackAt d ptr hi),
      load .ld 13 10 8 (d.caller+0x18) (rv_next% strPC [2]) (keepStackAt d len hi)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

theorem emptyRun (d : LogFrame) (r : RegMap) (v : PAddr) (st : Bytes) (rest : Memory) :
    Early.run writerPC (frame (writerRegs (strArg r v d) d) st rest) empty Allocation.imageBank =
      some (returnPC,frame (afterEmpty r v d) st rest) := by
  refine (WriteStr.zero (r := writerRegs (strArg r v d) d) (Node.Cpus.memory st rest)
    Allocation.imageBank (by kernel_rfl)).trans ?_
  unfold WriteStr.target
  rw [show (writerRegs (strArg r v d) d).get 1 = returnPC by kernel_rfl]
  cases d <;> kernel_rfl

theorem emptyDisplay (d : LogFrame) (r : RegMap) (v : PAddr) (data : Tables img)
    (h : LogArgs d (Node.Cpus.memory st rest))
    (ro : ReadOnly img (Node.Cpus.memory (buffer r st d) rest)) :
    Early.run (rv_pc% KA.fmtWrite [26]) (frame (second r v d) (buffer r st d) rest)
      (invoke ++ (str ++ (padding ++ (emit ++ empty)))) Allocation.imageBank =
      some (returnPC,frame (afterEmpty r v d) (stored r v st d) rest) := by
  have sp : (strArg r v d).get 2 = (localSP d) := by kernel_rfl
  have fmt : (strArg r v d).get 10 = (localSP d) := by kernel_rfl
  exact chain (invokeSecond d r v h) (chain (strRun d r v h) (chain (padRun d _ _ _ sp fmt)
    (chain (emitRun d data (ReadOnly.newStack ro _) sp fmt) (emptyRun d r v _ _))))

end M0.Runtime.Format.Console
