import M0.DeviceTree.Node.Tag

/-! The compiled loop reads the second token using four negative
offsets and checks whether to skip it. Here the non-NOP path is taken. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 7000000
set_option maxRecDepth 65536

def prepared (r : RegMap) (n : PAddr) :=
  ((r.set 13 4).set 23 n).set 25 0

theorem prepare {r : RegMap} {p n : PAddr} (cur : Cursor r p n) : prepared r n = r := by
  simp only [prepared, set_known r _ _ cur.word, set_known r _ _ cur.total, set_known r _ _ cur.off]

def lookAhead (r : RegMap) (n : PAddr) :=
  (((wordReady r).set 27 4).set 10 (n-4)).set 10 (n-4)

def fetch (r : RegMap) (p n : PAddr) :=
  let r := ((lookAhead r n).set 19 (p+8)).set 19 (p+8+4)
  ((r.set 11 (n-12)).set 12 0x4000000).set 13 7

def reversed (t : Nat) := BitVec.ofNat 64 (t * 0x1000000)

def scanned (r : RegMap) (p n : PAddr) (t : Nat) :=
  let r := ((fetch r p n).set 14 0).set 15 0
  let r := (r.set 16 (BitVec.ofNat 64 t)).set 17 0
  let r := ((r.set 14 0).set 15 0).set 16 (reversed t)
  ((r.set 14 0).set 15 (reversed t)).set 14 (reversed t)

private theorem addr (v : PAddr) (k : BitVec 12) (off : PAddr)
    (h : 4 + BitVec.signExtend 64 k = off := by decide +kernel) :
    v + 4 + BitVec.signExtend 64 k = v + off := by rw [BitVec.add_assoc, h]

theorem scanTag (c : Context) {r : RegMap} {st : Bytes} {m : Memory} {p n : PAddr}
    (cur : Cursor r p n) (v : View st p n) {t : Nat} (tag : Tag c.bank st m (p+8) t)
    (tok : t = 1 ∨ t = 2 ∨ t = 3) :
    program.run c.bank (rv_pc% KA.nodeFind [280]) (frame (wordReady r) st m) 1 =
      some ((rv_pc% KA.nodeFind [307]), frame (scanned r p n t) st m) := by
  conv => lhs; rw [← prepare cur]
  rw [one Blocks.nodeFind_at280]
  simp only [sites, Blocks.nodeFind_at280, basic, Option.getD_some]
  rw [core (rv_pc% KA.nodeFind [281]) 27 4,
      core (rv_pc% KA.nodeFind [282]) 10 (applyWord (· - ·) n 4), applyWord_eq,
      core (rv_pc% KA.nodeFind [283]) 10 (applyWord (· - ·) (n-4) 0),
      show applyWord (· - ·) (n-4) 0 = n-4 by simp [applyWord_eq], prepare cur]
  change Early.run _ (frame (lookAhead r n) _ m) _ _ = _
  rw [stackLoad c .ld 19 2 8 (KA.sp - 0x3338) (rv_pc% KA.nodeFind [284]) 0xcc8
        (topAddr (lookAhead r n) 8 _ cur.sp)]
  simp only [Load.extend, Load.width, v.ptr]
  rw [core (rv_pc% KA.nodeFind [285]) 19 (applyWord (· + ·) (p+8) 4), applyWord_eq,
      core (rv_pc% KA.nodeFind [286]) 11 (applyWord (· + ·) (n-4) (-8)),
      show applyWord (· + ·) (n-4) (-8) = n-12 by
        rw [applyWord_eq, ← BitVec.sub_eq_add_neg, BitVec.sub_sub]; rfl,
      core (rv_pc% KA.nodeFind [287]) 12 0x4000000, core (rv_pc% KA.nodeFind [288]) 13 7]
  change Early.run _ (frame (fetch r p n) _ m) _ _ = _
  erw [byteLoad (r := (fetch r p n)) false 14 19 (-3) (rv_pc% KA.nodeFind [289]) tag.b1 (addr (p+8) (-3) 1),
      byteLoad (r := ((fetch r p n).set 14 0)) false 15 19 (-2) (rv_pc% KA.nodeFind [290]) tag.b2 (addr (p+8) (-2) 2),
      byteLoad (r := (((fetch r p n).set 14 0).set 15 0)) true 16 19 (-1) (rv_pc% KA.nodeFind [291]) tag.lo (addr (p+8) (-1) 3),
      byteLoad (r := ((((fetch r p n).set 14 0).set 15 0).set 16 (BitVec.signExtend 64 (BitVec.ofNat 8 t)))) false 17 19 (-4) (rv_pc% KA.nodeFind [292]) tag.hi (addr (p+8) (-4) 0)]
  rcases tok with rfl | rfl | rfl <;> rfl

def beforeProperty (r : RegMap) (p n : PAddr) (t : Nat) :=
  (((scanned r p n t).set 19 (p+8)).set 20 0x3000000).set 21 3

def propLoop := rv_pc% KA.nodeFind [310]

theorem restorePtr (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (p n : PAddr) (t : Nat) :
    program.run c.bank (rv_pc% KA.nodeFind [307]) (frame (scanned r p n t) st m) 1 =
      some (propLoop, frame (beforeProperty r p n t) st m) := by
  rw [one Blocks.nodeFind_at307]
  simp only [sites, Blocks.nodeFind_at307, basic, Option.getD_some]
  rw [core (rv_pc% KA.nodeFind [308]) 19 (applyWord (· + ·) (p+8+4) (-4)),
      show applyWord (· + ·) (p+8+4) (-4) = p+8 by rw [applyWord_eq, BitVec.add_assoc]; simp]
  rfl

theorem readTag (c : Context) {r : RegMap} {st : Bytes} {m : Memory} {p n : PAddr}
    (cur : Cursor r p n) (v : View st p n) (size : 12 ≤ n.toNat)
    {t : Nat} (tag : Tag c.bank st m (p+8) t) (tok : t = 1 ∨ t = 2 ∨ t = 3) :
    program.run c.bank nextToken (frame r st m) 4 =
      some (propLoop, frame (beforeProperty r p n t) st m) :=
  Program.chain (Program.chain (enough c m cur size) (scanTag c cur v tag tok))
    (restorePtr c r st m p n t)

end M0.Runtime.Node
