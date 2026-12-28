import M0.Runtime.Format.Hex
import MachCSL.Binary.Function

/-! Successful return from the OSTD logger with interrupts already
disabled. The byte release must preserve the adjacent Once state. -/
namespace M0.Runtime.Format.Console.Unlock
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 32768

def entry := KA.writeLog + 0xe4
def popPC := KA.writeLog + 0xf6

def snapshot : Binary.Snapshot :=
  [⟨entry.toNat,14,0x4509c481000400a30310000fed11⟩,
   ⟨popPC.toNat,12,0xd5178082616564e6740670a6⟩]

def unlockSites : List Site := rv_sites% snapshot [entry,KA.writeLog+0xf0]
def popSites : List Site := rv_sites% snapshot [popPC,KA.writeLog+0x100]
def sites := unlockSites ++ popSites

def lockByte := Rust.serialPA + 1
def release (m : Memory) := Allocation.put lockByte 1 0 m

def regs (r : RegMap) (ys : Bytes) : RegMap :=
  (((r.set 1 resumePC).set 8 (read ys 0x3de0 8)).set 9 (read ys 0x3dd8 8)).set 2 metaSP

structure Post (b : BootConfig) (ys : Bytes) (m : Memory) (q : RegMap) (rest : Memory) : Prop where
  stack : q.get 2 = metaSP
  gp : bootGP q
  limit : q.get 18 = b.limit
  ra : q.get 1 = resumePC
  s0 : q.get 8 = read ys 0x3de0 8
  s1 : q.get 9 = read ys 0x3dd8 8
  status : q.get 10 = 0
  serial : Report.Word (Node.Cpus.memory ys rest) Rust.serialPA 4 2
  writes : Allocation.Writes (Node.Cpus.memory ys m) (Node.Cpus.memory ys rest) lockByte 1
  shape : (Node.Cpus.memory ys rest).map View.area = (Node.Cpus.memory ys m).map View.area

open Iris Iris.BI

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (r : RegMap) (ys : Bytes) (m : Memory) : Binary.Contract GF where
  entry := entry
  exitPC := resumePC
  code := Early.code sites
  pre := (frame r ys m).own cpu
  post := iprop% ⌜Post b ys m (regs r ys) (release m)⌝ ∗
    (frame (regs r ys) ys (release m)).own cpu

end M0.Runtime.Format.Console.Unlock
