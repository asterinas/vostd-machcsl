import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Dive.Code
import M0.Runtime.Metadata.Borrow.Dive.Read
import M0.Runtime.Metadata.Borrow.Skip.Linear

/-! Contract for the non-leaf edge of the recursive walker. The
callee's page address, next level, and saved flags come from the
input registers and loaded PTE. No page contents are overwritten. -/
namespace M0.Runtime.Metadata.Borrow.Dive
open MachCSL LeanRV64D M0.Early M0.Mapped
open Iris Iris.BI

def tested (s : State) (pte : PAddr) := (s.set 10 pte).set 11 (pte &&& 15)

def childPA (s : State) := (s.regs.get 10 <<< 2) &&& s.regs.get 22

def enter (s : State) : State :=
  let pte := s.regs.get 10
  let shifts := (s.set 11 (pte <<< 2)).set 10 (pte >>> 2)
  let saved := (shifts.set 18 (childPA s)).set 23 ((pte >>> 2) &&& 0x80)
  let args := (saved.set 10 (childPA s)).set 11 (s.regs.get 9)
  (args.set 1 (rv_next% startPC [6])).set 1 returnPC

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF where
  entry := startPC
  exitPC := Root.dfsPC
  code := rows
  pre := s.own cpu
  post := (enter s).own cpu

/-- A recursive call through a high mapping slot. The cursor holds the
parent entry until the recursive invocation returns. -/
structure Descent (slot : Cell) (page depth : PAddr) (before z t : State) : Prop where
  state : t = enter (tested before slot.word)
  root : t.regs.get 10 = page
  level : t.regs.get 11 = depth
  ret : t.regs.get 1 = returnPC
  cursor : t.regs.get 19 = slot.va
  stack : t.regs.get 2 = z.regs.get 2
  mem : t.mem = z.mem

abbrev Post (z t : State) := Descent .root KA.bootL3 3 (Skip.atHigh z) z t

end M0.Runtime.Metadata.Borrow.Dive
