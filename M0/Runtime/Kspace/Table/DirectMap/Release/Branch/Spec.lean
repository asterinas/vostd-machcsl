import M0.Runtime.Metadata.Borrow.Encode.Pointer
import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Code
import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Link
import M0.Runtime.Kspace.Table.DirectMap.Release.Scan.Link
import M0.Runtime.Kspace.Table.Cursor.Dfs.Decode.Proof
import M0.Runtime.Kspace.Table.Cursor.Dfs.Descend.Spec
import M0.Runtime.Metadata.Scan.Route

/-! A recursive release follows the current pointer and intersects
the half-open request with the address range of that entry. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

variable {b : BootConfig} {s t u v w : State} {a child : PAddr} {d i : Nat} {r : Slice} {f : Bytes}

structure Ready (b : BootConfig) (s : State) (a child : PAddr) (r : Slice) (i : Nat)
    (f : Bytes) : Prop where
  frame : Slot.Frame b a
  region : Memset.Region b.ram a 4096
  args : Scan.Args s a (i+1) r.first
  index : i < 512
  slot : Table.Enter.selected f i = Encode.encoded child 0
  fits : Encode.Fits child
  node : s.regs.get 8 = Slot.va a 0
  level : Report.Word s.mem (Slot.pa b a 0 + 3) 1 r.depth.level
  low : s.regs.get 18 = r.low
  high : s.regs.get 9 = r.high
  current : s.regs.get 19 = Step.lower r i
  following : s.regs.get 26 = Step.lower r (i+1)
  bias : s.regs.get 25 = Setup.metaBase
  mask : s.regs.get 27 = Cursor.Dfs.Start.ppnMask

structure Post (s t : State) (child : PAddr) (r : Slice) (i : Nat) : Prop where
  ra : t.regs.get 1 = stepPC
  ptr : t.regs.get 10 = Slot.va child 0
  base : t.regs.get 11 = Step.lower r i
  low : t.regs.get 12 = if (Step.lower r i).ult r.low then r.low else Step.lower r i
  high : t.regs.get 13 = if r.high.ult (Step.lower r (i+1)) then r.high else Step.lower r (i+1)
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,12,13] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a child : PAddr) (r : Slice) (i : Nat) (f : Bytes) :
    Binary.Contract GF where
  entry := startPC
  exitPC := entryPC
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Post s t child r i⌝ ∗ t.own cpu ∗ block a 4096 f

theorem ofEnter (h : Enter.Ready b s a d r) (out : Enter.Post b s t a d r)
    (region : Memset.Region b.ram a 4096) (eq : r.stop = i+1)
    (slot : Table.Enter.selected f i = Encode.encoded child 0) (fits : Encode.Fits child) :
    Ready b t a child r i f := by
  have bound := (Slice.indices h.valid).2
  exact ⟨h.frame,region,eq ▸ out.args,by omega,slot,fits,out.node,out.level,out.low,out.high,
    by rw [out.current,eq,Nat.add_sub_cancel,BitVec.mul_comm]; rfl,
    by rw [out.following,eq,BitVec.mul_comm]; rfl,out.bias,out.mask⟩

end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
