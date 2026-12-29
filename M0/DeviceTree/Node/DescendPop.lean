import M0.DeviceTree.Node.Descendant
import M0.DeviceTree.Ascii.Frame

/-! Pop the iterator frame at the recursive stack depth, retaining
the six-byte component and the caller's cursor and result pointers. -/

namespace M0.Runtime.Node.Descendant
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

structure Piece (r : RegMap) : Prop where
  sp : r.get 2 = KA.sp - 0x3490
  slice : r.get 9 = KA.sp - 0x31b0
  key : r.get 10 = Find.keyVA + 1
  len : r.get 11 = 6
  tree : r.get 18 = KA.deviceTree
  out : r.get 8 = rootOut

def restored (r : RegMap) (st : Bytes) :=
  let r := ((r.set 1 (rv_pc% KA.nodeFind [37])).set 8 rootOut).set 9 (KA.sp - 0x31b0)
  let r := ((r.set 18 KA.deviceTree).set 19 (read st 0xb48 8)).set 20 (read st 0xb40 8)
  let r := ((r.set 21 (read st 0xb38 8)).set 22 (read st 0xb30 8)).set 23 (read st 0xb28 8)
  let r := ((r.set 24 (read st 0xb20 8)).set 25 (read st 0xb18 8)).set 26 (read st 0xb10 8)
  r.set 2 (KA.sp - 0x3490)

theorem pop (c : Context) {r : RegMap} {st : Bytes} (m : Memory) (h : State r st) :
    program.run c.bank (rv_pc% KA.splitNext [87]) (frame r st m) 1 =
      some ((rv_pc% KA.nodeFind [37]), frame (restored r st) st m) := by
  have sp : r.get 2 = Stack.addr 0xb10 := h.sp
  have top : applyWord (· + ·) (r.get 2) 96 = KA.sp - 0x3490 := by
    rw [sp]; decide +kernel
  rw [one Blocks.splitNext_at87]
  simp only [sites, Blocks.splitNext_at87, basic, Option.getD_some]
  rw [Ascii.restore c 1 0xb10 88 (rv_pc% KA.splitNext [88]) (rv_pc% KA.nodeFind [37])
        (by exact sp) (by decide) (by decide +kernel) h.ra,
      Ascii.restore c 8 0xb10 80 (rv_pc% KA.splitNext [89]) rootOut
        (by exact sp) (by decide) (by decide +kernel) h.out,
      Ascii.restore c 9 0xb10 72 (rv_pc% KA.splitNext [90]) (KA.sp - 0x31b0)
        (by exact sp) (by decide) (by decide +kernel) h.slice,
      Ascii.restore c 18 0xb10 64 (rv_pc% KA.splitNext [91]) KA.deviceTree
        (by exact sp) (by decide) (by decide +kernel) h.tree,
      Ascii.restore c 19 0xb10 56 (rv_pc% KA.splitNext [92]) (read st 0xb48 8)
        (by exact sp) (by decide) (by decide +kernel) rfl,
      Ascii.restore c 20 0xb10 48 (rv_pc% KA.splitNext [93]) (read st 0xb40 8)
        (by exact sp) (by decide) (by decide +kernel) rfl,
      Ascii.restore c 21 0xb10 40 (rv_pc% KA.splitNext [94]) (read st 0xb38 8)
        (by exact sp) (by decide) (by decide +kernel) rfl,
      Ascii.restore c 22 0xb10 32 (rv_pc% KA.splitNext [95]) (read st 0xb30 8)
        (by exact sp) (by decide) (by decide +kernel) rfl,
      Ascii.restore c 23 0xb10 24 (rv_pc% KA.splitNext [96]) (read st 0xb28 8)
        (by exact sp) (by decide) (by decide +kernel) rfl,
      Ascii.restore c 24 0xb10 16 (rv_pc% KA.splitNext [97]) (read st 0xb20 8)
        (by exact sp) (by decide) (by decide +kernel) rfl,
      Ascii.restore c 25 0xb10 8 (rv_pc% KA.splitNext [98]) (read st 0xb18 8)
        (by exact sp) (by decide) (by decide +kernel) rfl,
      Ascii.restore c 26 0xb10 0 (rv_pc% KA.splitNext [99]) (read st 0xb10 8)
        (by exact sp) (by decide) (by decide +kernel) rfl,
      core (rv_pc% KA.splitNext [100]) 2 (applyWord (· + ·) (r.get 2) 96), top]
  rfl

theorem back (c : Context) {r : RegMap} {st : Bytes} (m : Memory) (h : State r st) :
    program.run c.bank (rv_pc% KA.splitNext [87]) (frame r st m) 2 =
      some ((rv_pc% KA.nodeFind [38]), frame (restored r st) st m) ∧ Piece (restored r st) := by
  refine ⟨Program.chain (n := 1) (pop c m h) ?_, rfl,rfl,h.key,h.len,rfl,rfl⟩
  have key : (restored r st).get 10 = Find.keyVA+1 := h.key
  rw [← set_known _ _ _ key]
  rw [one Blocks.nodeFind_at37]
  rfl

end M0.Runtime.Node.Descendant
