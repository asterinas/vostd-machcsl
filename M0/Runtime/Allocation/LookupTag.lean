import M0.Code.Advance
import M0.Runtime.Allocation.LookupEntry

/-! Decode a property tag at an arbitrary structure-block cursor.
Only the first four bytes and the live slice length are read here. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

def readPC := rv_pc% KA.cpuProperty [38]
def resumePC := rv_pc% KA.cpuProperty [41]
def nopPC := rv_pc% KA.cpuProperty [52]
def checkPC := rv_pc% KA.cpuProperty [59]
def callPC := rv_pc% KA.cpuProperty [60]
def afterPC := rv_pc% KA.cpuProperty [65]

def head (r : RegMap) (p : PAddr) :=
  ((r.set 11 p).set 10 (r.get 10 + 4)).set 11 (p + 4)

def cursorPC (initial : Bool) := if initial then loopPC else resumePC

def cursorRegs (u : RegMap) (p : PAddr) (initial : Bool) := if initial then u else head u p

def tagPC (tok : Nat) := if tok = 4 then nopPC else checkPC

def tagValue (tok : Nat) := BitVec.ofNat 64 (tok * 0x1000000)

def bytes (r : RegMap) (tok : Nat) :=
  (((r.set 12 0).set 13 0).set 14 (BitVec.signExtend 64 (BitVec.ofNat 8 tok))).set 15 0

def tagged (r : RegMap) (p : PAddr) (tok := 3) :=
  let u := bytes (head r p) tok
  let s := ((u.set 12 0).set 13 0).set 14 (tagValue tok)
  ((s.set 12 0).set 13 (tagValue tok)).set 12 (tagValue tok)

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

variable {u : RegMap} {p : PAddr}

theorem enough (h : Regs r u off) (bank : RamBank) (st : Bytes) (m : Memory)
    (size : 4 ≤ (u.get 10).toNat) :
    program.run bank loopPC (frame u st m) 1 = some (readPC,frame u st m) := by
  have cond : bcond .BLTU (u.get 10) (u.get 21) = false := by
    rw [h.four]
    simp only [bcond,BitVec.ult,decide_eq_false_iff_not]
    exact Nat.not_lt.mpr size
  rw [one Blocks.cpuProperty_at37]
  simp only [sites,Blocks.cpuProperty_at37,basic,Option.getD_some]
  rw [Runtime.Stack.branch .BLTU 10 21 0x78 false readPC cond]
  rfl

private theorem shift (p : PAddr) (k : Nat) (n : Nat) (h : k+n = 4) :
    p+4 + (-BitVec.ofNat 64 k) = p + BitVec.ofNat 64 n := by
  rw [BitVec.add_assoc,← BitVec.sub_eq_add_neg]
  have eq : 4#64 - BitVec.ofNat 64 k = BitVec.ofNat 64 n := by
    rw [show 4#64 = BitVec.ofNat 64 (n+k) by rw [Nat.add_comm,h],
      BitVec.ofNat_add,BitVec.add_sub_cancel]
  exact congrArg (p + ·) eq

private theorem prelude (c : Runtime.Stack.Context) (layout : Layout off out) (h : Regs r u off)
    (ptr : read st off 8 = p) (m : Memory) :
    program.run c.bank readPC (frame u st m) 1 =
      program.run c.bank resumePC (frame (head u p) st m) 1 := by
  have hi : 0x3d20 ≤ Runtime.Stack.size := by decide +kernel
  have before := layout.before
  rw [one Blocks.cpuProperty_at38,one Blocks.cpuProperty_at41]
  simp only [sites,Blocks.cpuProperty_at38,Blocks.cpuProperty_at41,basic,Option.getD_some]
  rw [Ascii.restoreAt c 11 off 0 (rv_next% readPC [1]) p h.sp layout.aligned (by omega) ptr,
    Runtime.Stack.core (rv_next% readPC [2]) 10 (applyWord (· + ·) (u.get 10) 4),
    Runtime.Stack.core (rv_next% readPC [3]) 11 (applyWord (· + ·) p 4),applyWord_eq,applyWord_eq]
  rfl

private theorem tag {tok : Nat} (c : Runtime.Stack.Context) (h : Regs r u off)
    (data : Node.Tag c.bank st m p tok) (kind : tok = 1 ∨ tok = 2 ∨ tok = 3 ∨ tok = 4) :
    program.run c.bank resumePC (frame (head u p) st m) 1 =
      some (tagPC tok,frame (tagged u p tok) st m) := by
  let a := head u p
  let b := a.set 12 0
  let d := b.set 13 0
  let f := d.set 14 (BitVec.signExtend 64 (BitVec.ofNat 8 tok))
  have e₁ : effective a 11 0xffd = p+1 := shift p 3 1 rfl
  have e₂ : effective b 11 0xffe = p+2 := shift p 2 2 rfl
  have e₃ : effective d 11 0xfff = p+3 := shift p 1 3 rfl
  have e₀ : effective f 11 0xffc = p+0 := shift p 4 0 rfl
  rw [one Blocks.cpuProperty_at41]
  simp only [sites,Blocks.cpuProperty_at41,basic,Option.getD_some]
  change Early.run _ (frame a st m) _ _ = _
  rw [Runtime.Stack.byteLoad false 12 11 0xffd (rv_next% readPC [4]) data.b1 e₁]
  change Early.run _ (frame b st m) _ _ = _
  rw [Runtime.Stack.byteLoad false 13 11 0xffe (rv_next% readPC [5]) data.b2 e₂]
  change Early.run _ (frame d st m) _ _ = _
  rw [Runtime.Stack.byteLoad true 14 11 0xfff (rv_next% readPC [6]) data.lo e₃]
  change Early.run _ (frame f st m) _ _ = _
  rw [Runtime.Stack.byteLoad false 15 11 0xffc (rv_next% readPC [7]) data.hi e₀]
  change Early.run _ (frame (bytes a tok) st m) _ _ = _
  rw [Runtime.Stack.core (rv_next% readPC [8]) 12 0, Runtime.Stack.core (rv_next% readPC [9]) 13 0,
    Runtime.Stack.core (rv_next% readPC [10]) 14 (tagValue tok) (ok := by
      intro mem
      rcases kind with rfl|rfl|rfl|rfl <;> kernel_rfl), Runtime.Stack.core (rv_next% readPC [11]) 12 0,
    Runtime.Stack.core (rv_next% readPC [12]) 13 (tagValue tok) (ok := by
      intro mem
      rcases kind with rfl|rfl|rfl|rfl <;> kernel_rfl), Runtime.Stack.core (rv_next% readPC [13]) 12 (tagValue tok) (ok := by
      intro mem
      rcases kind with rfl|rfl|rfl|rfl <;> kernel_rfl)]
  change Early.run _ (frame (tagged u p tok) st m) _ _ = _
  by_cases isNop : tok = 4
  · have cond : bcond .BNE ((tagged u p tok).get 12) ((tagged u p tok).get 22) = false := by
      change bcond .BNE (tagValue tok) (u.get 22) = false
      rw [h.nop,isNop]
      decide +kernel
    rw [Runtime.Stack.branch .BNE 12 22 0x16 false nopPC cond,tagPC,ite_eq_left isNop]
    rfl
  · have cond : bcond .BNE ((tagged u p tok).get 12) ((tagged u p tok).get 22) = true := by
      change bcond .BNE (tagValue tok) (u.get 22) = true
      rw [h.nop]
      rcases kind with rfl|rfl|rfl|rfl <;> first | contradiction | decide +kernel
    rw [Runtime.Stack.branch .BNE 12 22 0x16 true checkPC cond,tagPC,ite_eq_right isNop]
    rfl

/-- A skipped NOP branches to the inner byte-load loop and bypasses both entry blocks. -/
theorem decode {tok : Nat} (c : Runtime.Stack.Context) (layout : Layout off out) (h : Regs r u off)
    (ptr : read st off 8 = p) (size : 4 ≤ (u.get 10).toNat)
    (data : Node.Tag c.bank st m p tok) (kind : tok = 1 ∨ tok = 2 ∨ tok = 3 ∨ tok = 4)
    (initial : Bool) :
    ∃ k, program.run c.bank (cursorPC initial) (frame (cursorRegs u p initial) st m) k =
      some (tagPC tok,frame (tagged u p tok) st m) := by
  have decoded := tag c h data kind
  cases initial with
  | false => exact ⟨1,decoded⟩
  | true =>
    rw [← prelude c layout h ptr] at decoded
    exact ⟨_,Program.chain (enough h c.bank st m size) decoded⟩

theorem property (h : Regs r u off) (p : PAddr) (bank : RamBank) (st : Bytes) (m : Memory) :
    program.run bank checkPC (frame (tagged u p) st m) 1 =
      some (callPC,frame (tagged u p) st m) := by
  have cond : bcond .BNE ((tagged u p).get 12) ((tagged u p).get 24) = false := by
    change bcond .BNE 0x03000000 (u.get 24) = false
    rw [h.prop]
    decide +kernel
  rw [one Blocks.cpuProperty_at59]
  simp only [sites,Blocks.cpuProperty_at59,basic,Option.getD_some]
  rw [Runtime.Stack.branch .BNE 12 24 0x3c false callPC cond]
  rfl

end M0.Runtime.Allocation.Processors.Lookup
