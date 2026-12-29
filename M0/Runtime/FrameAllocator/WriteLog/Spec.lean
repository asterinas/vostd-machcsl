import M0.Runtime.FrameAllocator.WriteLog.Code
import M0.Runtime.FrameAllocator.Feed.Globals
import M0.Runtime.Metadata.Lock

/-! The runtime logger reads the custom dispatch byte and falls back to
the serial port. Track its argument triple and its own saved registers
independently from the range record supplied by the caller. -/
namespace M0.Runtime.FrameAllocator.WriteLog
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open Report (Word)

def stack := Take.stack+(-112)
def record := Take.stack+0x180
def argLevel := KA.writeLog+0x46+(-0x1000)+(-0x338)
def argName := KA.writeLog+0x54+0x7000+0x226
def argData := KA.writeLog+0x64+0x7000+0x20c

structure Ready (s : State) (lo hi : PAddr) : Prop where
  sp : s.regs.get 2 = Take.stack
  ptr : s.regs.get 10 = record
  space : Walk.StackSpace s.mem
  custom : Word s.mem (Logger.logPA+24) 1 0
  serial : Word s.mem Rust.serialPA 4 2
  fields : Feed.Record s.mem Take.stack lo hi

structure Saved (m : Memory) (r : RegMap) : Prop where
  link : Word m (physical (stack+104)) 8 (r.get 1)
  s0 : Word m (physical (stack+96)) 8 (r.get 8)
  s1 : Word m (physical (stack+88)) 8 (r.get 9)

structure Args (m : Memory) : Prop where
  level : Word m (physical (stack+15)) 1 6
  present : Word m (physical (stack+16)) 8 1
  empty : Word m (physical (stack+24)) 8 0
  payload : Word m (physical (stack+32)) 8 (record+16)
  first : Word m (physical (stack+40)) 8 (stack+15)
  levelFmt : Word m (physical (stack+48)) 8 argLevel
  second : Word m (physical (stack+56)) 8 (stack+16)
  nameFmt : Word m (physical (stack+64)) 8 argName
  third : Word m (physical (stack+72)) 8 (stack+32)
  dataFmt : Word m (physical (stack+80)) 8 argData

structure Entered (r : RegMap) : Prop where
  ra : r.get 1 = KA.writeLog+0xe4
  sp : r.get 2 = stack
  serial : r.get 8 = KA.serialPort
  disabled : r.get 9 = 0
  out : r.get 10 = KA.serialPort+2
  vtable : r.get 11 = KA.roStart+0x3798
  fmt : r.get 12 = KA.roStart+0xaec
  args : r.get 13 = stack+40

structure Post (s t : State) (lo hi : PAddr) : Prop where
  enter : Entered t.regs
  keeps : ∀ k : BitVec 5, k ∉ [1,2,8,9,10,11,12,13,14] → t.regs.get k = s.regs.get k
  space : Walk.StackSpace t.mem
  saved : Saved t.mem s.regs
  args : Args t.mem
  fields : Feed.Record t.mem Take.stack lo hi
  locked : Word t.mem Rust.serialPA 4 0x102
  trace : ∃ m, Writes s.mem m (physical stack) 112 ∧ t.mem = Metadata.acquire m

theorem ready {fresh : Bool} {img : Image} {s t : State} {lo hi : PAddr}
    (globals : Feed.Globals img s.mem fresh) (h : Feed.Log.Post s t lo hi) : Ready t lo hi :=
  let g := globals.log h
  ⟨h.sp,h.a0,h.space,g.custom,g.serial,h.record⟩

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (lo hi : PAddr) : Binary.Contract GF where
  entry := KA.writeLog
  exitPC := KA.fmtWrite
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t lo hi⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.WriteLog
