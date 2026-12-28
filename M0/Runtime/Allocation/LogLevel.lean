import M0.Runtime.Allocation.LogCall

/-! The command-line result becomes the runtime log level. The static
read-only lookup maps level eight to maximum level five. -/

namespace M0.Runtime.Allocation.Log
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def lookup := KA.highPA (KA.roStart + 0x3368)
def levels (m : Memory) := put Logger.maxPA 8 5 (put Logger.logPA 1 8 m)
def beforeLevel (r : RegMap) :=
  let s := ((r.set 10 (Logger.afterCall + 0x36000)).set 12 (Logger.afterCall + 4 + 0x25000)).set 13 8
  s.set 12 (KA.roStart + 0x3360)
def atLookup (r : RegMap) := (beforeLevel r).set 12 (KA.roStart+0x3368)
def atMax (r : RegMap) := ((atLookup r).set 10 5).set 11 (KA.ostdInit + 0x5a + 0x39000)

variable {b : BootConfig} {m : Memory} {r : RegMap}

private theorem level {allowHigh : Bool} (p : Plan b allowHigh) (h : Has m Logger.logPA 1) (r : RegMap) :
    program.step b.ram Logger.afterCall ⟨Logger.parsed r,m⟩ =
      suffixRun b4 5 b.ram (KA.ostdInit+0x54,⟨beforeLevel (Logger.parsed r),
        put Logger.logPA 1 8 m⟩) := by
  have eq : program.step b.ram Logger.afterCall ⟨Logger.parsed r,m⟩ =
      (Act.run (KA.ostdInit+0x50) (KA.ostdInit+0x54) ⟨beforeLevel (Logger.parsed r),m⟩
        (.store .sb 10 11 0x886) b.ram).bind (suffixRun b4 5 b.ram) := by kernel_rfl
  rw [eq, store (op := .sb) (r := beforeLevel (Logger.parsed r)) (rs := 10) (rt := 11) (k := 0x886)
    (va := KA.logLevel) (a := Logger.logPA)
    (by change Logger.afterCall + 0x36000 + BitVec.signExtend 64 (0x886#12) = _; decide +kernel) (by rfl) (p.legal KA.logLevel 1) h,
    Option.bind_some]
  rfl

private theorem find {allowHigh : Bool} (p : Plan b allowHigh) (h : Word m lookup 1 5) (r : RegMap) :
    suffixRun b4 5 b.ram (KA.ostdInit+0x54,⟨beforeLevel r,m⟩) =
      suffixRun b4 7 b.ram (KA.ostdInit+0x5a,⟨(atLookup r).set 10 5,m⟩) := by
  have add : suffixRun b4 5 b.ram (KA.ostdInit+0x54,⟨beforeLevel r,m⟩) =
      suffixRun b4 6 b.ram (KA.ostdInit+0x56,⟨atLookup r,m⟩) := by
    have step (q : RegMap) : suffixRun b4 5 b.ram (KA.ostdInit+0x54,⟨q,m⟩) =
        (Act.run (KA.ostdInit+0x54) (KA.ostdInit+0x56) ⟨q,m⟩
          (.core (.simple (.add 12 12 13))) b.ram).bind (suffixRun b4 6 b.ram) := by kernel_rfl
    have val : Act.run (KA.ostdInit+0x54) (KA.ostdInit+0x56) ⟨beforeLevel r,m⟩
        (.core (.simple (.add 12 12 13))) b.ram =
        some (KA.ostdInit+0x56, ⟨atLookup r,m⟩) := by kernel_rfl
    rw [step,val,Option.bind_some]
  have eq (q : RegMap) : suffixRun b4 6 b.ram (KA.ostdInit+0x56,⟨q,m⟩) =
      (Act.run (KA.ostdInit+0x56) (KA.ostdInit+0x5a) ⟨q,m⟩
        (.load .lbu 10 12 0) b.ram).bind (suffixRun b4 7 b.ram) := by kernel_rfl
  rw [add,eq,load (op := .lbu) (r := atLookup r) (d := 10) (rs := 12) (k := 0)
    (va := KA.roStart+0x3368) (a := lookup) (by rfl) (by rfl)
    (p.legal (KA.roStart+0x3368) 1) h (by decide),Option.bind_some]
  rfl

private theorem maximum {allowHigh : Bool} (p : Plan b allowHigh) (h : Has m Logger.maxPA 8) (r : RegMap) :
    suffixRun b4 7 b.ram (KA.ostdInit+0x5a,⟨(atLookup r).set 10 5,m⟩) =
      suffixRun b4 9 b.ram (KA.ostdInit+0x62,⟨atMax r,put Logger.maxPA 8 5 m⟩) := by
  have add : suffixRun b4 7 b.ram (KA.ostdInit+0x5a,⟨(atLookup r).set 10 5,m⟩) =
      suffixRun b4 8 b.ram (KA.ostdInit+0x5e,⟨atMax r,m⟩) := by
    have step (q : RegMap) : suffixRun b4 7 b.ram (KA.ostdInit+0x5a,⟨q,m⟩) =
        (Act.run (KA.ostdInit+0x5a) (KA.ostdInit+0x5e) ⟨q,m⟩
          (.core (.simple (.auipc 11 0x39))) b.ram).bind (suffixRun b4 8 b.ram) := by kernel_rfl
    have val : Act.run (KA.ostdInit+0x5a) (KA.ostdInit+0x5e) ⟨(atLookup r).set 10 5,m⟩
        (.core (.simple (.auipc 11 0x39))) b.ram =
        some (KA.ostdInit+0x5e, ⟨atMax r,m⟩) := by kernel_rfl
    rw [step,val,Option.bind_some]
  have eq (q : RegMap) : suffixRun b4 8 b.ram (KA.ostdInit+0x5e,⟨q,m⟩) =
      (Act.run (KA.ostdInit+0x5e) (KA.ostdInit+0x62) ⟨q,m⟩
        (.store .sd 11 10 0xc54) b.ram).bind (suffixRun b4 9 b.ram) := by kernel_rfl
  rw [add,eq,store (op := .sd) (r := atMax r) (rs := 11) (rt := 10) (k := 0xc54)
    (va := KA.maxLogLevel) (a := Logger.maxPA)
    (by change KA.ostdInit + 0x5a + 0x39000 + BitVec.signExtend 64 (0xc54#12) = _; decide +kernel) (by rfl)
    (p.legal KA.maxLogLevel 8) h,Option.bind_some]
  rfl

theorem setup {allowHigh : Bool} (p : Plan b allowHigh) (levelCell : Has m Logger.logPA 1)
    (maxCell : Has m Logger.maxPA 8) (sample : Word m lookup 1 5) (r : RegMap) :
    program.run b.ram Logger.afterCall ⟨Logger.parsed r,m⟩ 2 =
      some (Logger.enterPC,⟨Logger.ready (Logger.parsed r),levels m⟩) := by
  have read : Word (put Logger.logPA 1 8 m) lookup 1 5 := other sample (by decide +kernel) _
  rw [Replay.Program.run,level p levelCell,find p read,maximum p (maxCell.put _ _ _)]
  rfl

end M0.Runtime.Allocation.Log
