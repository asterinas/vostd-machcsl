import M0.DeviceTree.Node.Utf8

/-! The aligned name field of the empty root occupies exactly four bytes.
These blocks perform two separate unsigned bounds checks. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

def rootRegs (r : RegMap) (p n : PAddr) : RegMap :=
  let r := ((r.set 2 (KA.sp - 0x3340)).set 9 (KA.sp - 0x31b0)).set 10 0
  let r := ((r.set 21 p).set 23 n).set 25 0
  (r.set 26 (n + (-4))).set 27 (n + (-4))

theorem rootRegs_eq {r : RegMap} {st : Bytes} {p n : PAddr} (h : Utf8 r st p n) :
    rootRegs r p n = r := by
  simp only [rootRegs, set_known r _ _ h.sp, set_known r _ _ h.slice,
    set_known r _ _ h.zero, set_known r _ _ h.start, set_known r _ _ h.length,
    set_known r _ _ h.offset, set_known r _ _ h.left, set_known r _ _ h.limit]

theorem afterToken {n : PAddr} (hn : 8 ≤ n.toNat) : 4 ≤ (n + (-4)).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_neg]
  change 4 ≤ (n.toNat + (2^64-4)%(2^64))%(2^64)
  omega

def padded (r : RegMap) : RegMap := ((r.set 11 0).set 11 0).set 14 4

theorem checkPad (c : Context) {r : RegMap} {st : Bytes} (m : Memory)
    {p n : PAddr} (h : Utf8 r st p n) (hn : 8 ≤ n.toNat) :
    program.run c.bank (rv_pc% KA.nodeFind [106]) (frame r st m) 1 =
      some ((rv_pc% KA.nodeFind [113]), frame (padded r) (write st 0xcf8 8 0) m) := by
  have load : effective r 2 0xb0 = KA.sp - 0x3290 := by
    rw [effective, h.sp]
    decide +kernel
  have store : effective (r.set 11 0) 2 0x38 = KA.sp - 0x3308 := by
    change r.get 2 + BitVec.signExtend 64 (0x38#12) = _
    rw [h.sp]
    decide +kernel
  have cond : bcond .BGEU ((padded r).get 26) ((padded r).get 14) = true := by
    change bcond .BGEU (r.get 26) 4 = true
    rw [h.left, bcond, BitVec.ult]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    exact Nat.not_lt.mpr (afterToken hn)
  rw [one Blocks.nodeFind_at106]
  simp only [sites, Blocks.nodeFind_at106, basic, Option.getD_some]
  rw [stackLoad c .ld 11 2 0xb0 (KA.sp - 0x3290) (rv_pc% KA.nodeFind [107]) 0xd70 load]
  simp only [Load.extend, Load.width, h.len]
  rw [stackStore c .sd 2 11 0x38 (KA.sp - 0x3308) (rv_pc% KA.nodeFind [108]) 0xcf8 store,
      core (rv_pc% KA.nodeFind [109]) 11 0, core (rv_pc% KA.nodeFind [110]) 14 4]
  change Early.run _ (frame (padded r) _ m) _ _ = _
  rw [branch .BGEU 26 14 8 true (rv_pc% KA.nodeFind [113]) cond]
  rfl

def aligned (r : RegMap) (p n : PAddr) : RegMap :=
  let r := ((padded r).set 11 p).set 13 (p+8)
  (r.set 11 0).set 12 (n + (-4))

theorem checkLimit (c : Context) {r : RegMap} {st : Bytes} (m : Memory)
    {p n : PAddr} (h : Utf8 r st p n) (hn : 8 ≤ n.toNat) :
    program.run c.bank (rv_pc% KA.nodeFind [113]) (frame (padded r) (write st 0xcf8 8 0) m) 1 =
      some ((rv_pc% KA.nodeFind [118]), frame (aligned r p n) (write st 0xcf8 8 0) m) := by
  have load : effective (((padded (rootRegs r p n)).set 11 p).set 13 (p+8)) 2 0x48 =
      KA.sp - 0x32f8 := by
    change KA.sp - 0x3340 + BitVec.signExtend 64 (0x48#12) = _
    decide +kernel
  have empty : read (write st 0xcf8 8 0) 0xd08 8 = 0 := h.empty
  have cond : bcond .BLTU ((aligned (rootRegs r p n) p n).get 27)
      ((aligned (rootRegs r p n) p n).get 14) = false := by
    change bcond .BLTU (n + (-4)) 4 = false
    rw [bcond, BitVec.ult]
    simp only [decide_eq_false_iff_not]
    exact Nat.not_lt.mpr (afterToken hn)
  rw [← rootRegs_eq h, one Blocks.nodeFind_at113]
  simp only [sites, Blocks.nodeFind_at113, basic, Option.getD_some]
  rw [core (rv_pc% KA.nodeFind [114]) 11 (applyWord (· + ·) 0 p),
    show applyWord (· + ·) 0 p = p by simp [applyWord_eq],
    core (rv_pc% KA.nodeFind [115]) 13 (applyWord (· + ·) p 8), applyWord_eq,
    stackLoad c .ld 11 2 0x48 (KA.sp - 0x32f8) (rv_pc% KA.nodeFind [116]) 0xd08 load]
  simp only [Load.extend, Load.width, empty]
  rw [core (rv_pc% KA.nodeFind [117]) 12 (applyWord (· + ·) 0 (n + (-4))),
    show applyWord (· + ·) 0 (n + (-4)) = n + (-4) by simp [applyWord_eq]]
  change Early.run _ (frame (aligned (rootRegs r p n) p n) _ m) _ _ = _
  rw [branch .BLTU 27 14 6 false (rv_pc% KA.nodeFind [118]) cond]
  rfl

end M0.Runtime.Node
