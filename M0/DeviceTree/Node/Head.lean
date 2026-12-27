import M0.DeviceTree.Node.Rules

/-! The length check and the first four byte fetches from the structure block. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def checked (r : RegMap) (n : PAddr) := (r.set 23 n).set 12 4

theorem lengthCheck (c : Context) {r : RegMap} {st : Bytes} (m : Memory)
    (slice : r.get 9 = KA.sp - 0x31b0) (n : PAddr) (len : read st 0xe58 8 = n) (enough : 4 ≤ n.toNat) :
    program.run c.bank (KA.nodeFind + 0x5c) (frame r st m) 1 =
      some (KA.nodeFind + 0x66, frame (checked r n) st m) := by
  have addr : effective r 9 8 = KA.sp - 0x31a8 := by
    rw [effective, slice]
    kernel_rfl
  have cond : bcond .BLTU n 4 = false := by
    simp only [bcond, BitVec.ult, decide_eq_false_iff_not]
    exact Nat.not_lt.mpr enough
  rw [one Blocks.b529]
  simp only [sites, Blocks.b529, basic, Option.getD_some]
  rw [stackLoad c .ld 23 9 8 (KA.sp - 0x31a8) (KA.nodeFind + 0x60) 0xe58 addr]
  change Early.run _ (frame (r.set 23 (read st 0xe58 8)) st m) _ _ = _
  rw [len, core (KA.nodeFind + 0x62) 12 4,
      branch (r := ((r.set 23 n).set 12 4)) .BLTU 23 12 0x22c false (KA.nodeFind + 0x66) cond]
  rfl

end M0.Runtime.Node
