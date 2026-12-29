import M0.Runtime.FrameAllocator.WriteLog.Code
import M0.Runtime.FrameAllocator.Feed.Globals
import M0.Runtime.Metadata.Lock

/-! The runtime logger reads the custom dispatch byte and falls back to
the serial port. Track its argument triple and its own saved registers
independently from the range record supplied by the caller. -/
namespace M0.Runtime.FrameAllocator.WriteLog
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris
open Report (Word)

namespace Place

def record : Place → PAddr
  | .allocator => Take.stack + 0x180
  | .kspace => caller .kspace + 0xd0

def ra : Place → PAddr
  | .allocator => Feed.entry
  | .kspace => Kspace.Record.exitPC

structure Static (m : Memory) (fmt len : PAddr) : Prop where
  enabled : Word m (physical (record .kspace)) 8 1
  zero : Word m (physical (record .kspace+8)) 8 0
  format : Word m (physical (record .kspace+16)) 8 fmt
  args : Word m (physical (record .kspace+24)) 8 len
  level : Word m (physical (record .kspace+68)) 1 6

def Fields (d : Place) (m : Memory) (lo hi : PAddr) : Prop :=
  match d with
  | .allocator => Feed.Record m Take.stack lo hi
  | .kspace => Static m lo hi

end Place

abbrev stack := Place.stack .allocator
abbrev record := Place.record .allocator
structure Ready (s : State) (lo hi : PAddr) (d : Place := .allocator) : Prop where
  sp : s.regs.get 2 = d.caller
  ptr : s.regs.get 10 = d.record
  space : Walk.StackSpace s.mem
  custom : Word s.mem Logger.customPA 1 0
  serial : Word s.mem Rust.serialPA 4 2
  fields : d.Fields s.mem lo hi

structure Saved (m : Memory) (r : RegMap) (d : Place := .allocator) : Prop where
  link : Word m (physical (d.stack+104)) 8 (r.get 1)
  s0 : Word m (physical (d.stack+96)) 8 (r.get 8)
  s1 : Word m (physical (d.stack+88)) 8 (r.get 9)

structure Args (m : Memory) (d : Place := .allocator) : Prop where
  level : Word m (physical (d.stack+15)) 1 6
  present : Word m (physical (d.stack+16)) 8 1
  empty : Word m (physical (d.stack+24)) 8 0
  payload : Word m (physical (d.stack+32)) 8 (d.record+16)
  first : Word m (physical (d.stack+40)) 8 (d.stack+15)
  levelFmt : Word m (physical (d.stack+48)) 8 KA.fmtLevel
  second : Word m (physical (d.stack+56)) 8 (d.stack+16)
  nameFmt : Word m (physical (d.stack+64)) 8 KA.fmtName
  third : Word m (physical (d.stack+72)) 8 (d.stack+32)
  dataFmt : Word m (physical (d.stack+80)) 8 KA.fmtArgs

structure Entered (r : RegMap) (d : Place := .allocator) : Prop where
  ra : r.get 1 = (rv_pc% KA.writeLog [75])
  sp : r.get 2 = d.stack
  serial : r.get 8 = KA.serialPort
  disabled : r.get 9 = 0
  out : r.get 10 = KA.serialPort+2
  vtable : r.get 11 = FrameMeta.logWriter
  fmt : r.get 12 = FrameMeta.logFormat
  args : r.get 13 = d.stack+40

structure Post (s t : State) (lo hi : PAddr) (d : Place := .allocator) : Prop where
  enter : Entered t.regs d
  keeps : ∀ k : BitVec 5, k ∉ [1,2,8,9,10,11,12,13,14] → t.regs.get k = s.regs.get k
  space : Walk.StackSpace t.mem
  saved : Saved t.mem s.regs d
  args : Args t.mem d
  fields : d.Fields t.mem lo hi
  locked : Word t.mem Rust.serialPA 4 0x102
  trace : ∃ m, Writes s.mem m (physical d.stack) 112 ∧ t.mem = Metadata.acquire m

theorem ready {fresh : Bool} {img : Image} {s t : State} {lo hi : PAddr}
    (globals : Feed.Globals img s.mem fresh) (h : Feed.Log.Post s t lo hi) : Ready t lo hi :=
  let g := globals.log h
  ⟨h.sp,h.a0,h.space,g.custom,g.serial,h.record⟩

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (lo hi : PAddr) (d : Place := .allocator) : Binary.Contract GF where
  entry := KA.writeLog
  exitPC := KA.fmtWrite
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t lo hi d⌝ ∗ t.own cpu

end M0.Runtime.FrameAllocator.WriteLog
