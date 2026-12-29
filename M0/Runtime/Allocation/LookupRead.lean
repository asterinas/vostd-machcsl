import M0.Runtime.Allocation.LookupFrame

/-! Read the seven-word FdtNode payload and put the requested key,
length and result pointer into callee-saved registers. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

def args (r : RegMap) :=
  ((r.set 9 (r.get 13)).set 18 (r.get 12)).set 8 (r.get 10)

def readNode (r : RegMap) (st : Bytes) (desc : Nat) :=
  let r := r.set 10 (read st (desc+88) 8)
  let r := r.set 12 (read st (desc+80) 8)
  let r := r.set 13 (read st (desc+56) 8)
  let r := r.set 14 (read st (desc+64) 8)
  let r := r.set 15 (read st (desc+72) 8)
  let r := r.set 16 (read st (desc+96) 8)
  let r := r.set 11 (read st (desc+104) 8)
  r

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

theorem remember (bank : RamBank) (r : RegMap) (st : Bytes) (m : Memory) :
    Early.run (rv_pc% KA.cpuProperty [11]) (frame r st m) (nextSites 11) bank =
      Early.run (rv_pc% KA.cpuProperty [14]) (frame (args r) st m) (nextSites 14) bank := by
  simp only [nextSites,sites,Blocks.cpuProperty_at0,basic,Option.getD_some,List.drop_succ_cons,List.drop_zero]
  rw [Runtime.Stack.core (rv_pc% KA.cpuProperty [12]) 9 (applyWord (· + ·) 0#64 (r.get 13)),
      Runtime.Stack.core (rv_pc% KA.cpuProperty [13]) 18 (applyWord (· + ·) 0#64 (r.get 12)),
      Runtime.Stack.core (rv_pc% KA.cpuProperty [14]) 8 (applyWord (· + ·) 0#64 (r.get 10))]
  simp only [applyWord_eq,BitVec.zero_add,args]

structure Placement (pos : Nat) : Prop where
  aligned : pos % 8 = 0
  above : 0x3d20 ≤ pos
  high : pos+112 ≤ Runtime.Stack.size

theorem readDescriptor {desc : Nat} (whereAt : Placement desc) (c : Runtime.Stack.Context) (st : Bytes) (m : Memory) (arg : r.get 11 = addr desc) :
    Early.run (rv_pc% KA.cpuProperty [14]) (frame r st m) (nextSites 14) c.bank =
      Early.run (rv_pc% KA.cpuProperty [21]) (frame (readNode r st desc) st m) (nextSites 21) c.bank := by
  simp only [nextSites,sites,Blocks.cpuProperty_at0,basic,Option.getD_some,List.drop_succ_cons,List.drop_zero]
  rw [loadSlot c 11 10 desc 88 (rv_pc% KA.cpuProperty [15]) (read st (desc+88) 8)
        (by exact arg) whereAt.aligned (by have := whereAt.high; omega) rfl,
      loadSlot c 11 12 desc 80 (rv_pc% KA.cpuProperty [16]) (read st (desc+80) 8)
        (by exact arg) whereAt.aligned (by have := whereAt.high; omega) rfl,
      loadSlot c 11 13 desc 56 (rv_pc% KA.cpuProperty [17]) (read st (desc+56) 8)
        (by exact arg) whereAt.aligned (by have := whereAt.high; omega) rfl,
      loadSlot c 11 14 desc 64 (rv_pc% KA.cpuProperty [18]) (read st (desc+64) 8)
        (by exact arg) whereAt.aligned (by have := whereAt.high; omega) rfl,
      loadSlot c 11 15 desc 72 (rv_pc% KA.cpuProperty [19]) (read st (desc+72) 8)
        (by exact arg) whereAt.aligned (by have := whereAt.high; omega) rfl,
      loadSlot c 11 16 desc 96 (rv_pc% KA.cpuProperty [20]) (read st (desc+96) 8)
        (by exact arg) whereAt.aligned (by have := whereAt.high; omega) rfl,
      loadSlot c 11 11 desc 104 (rv_pc% KA.cpuProperty [21]) (read st (desc+104) 8)
        (by exact arg) whereAt.aligned (by have := whereAt.high; omega) rfl]
  rfl

end M0.Runtime.Allocation.Processors.Lookup
