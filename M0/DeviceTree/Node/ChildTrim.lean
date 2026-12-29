import M0.DeviceTree.Node.FirstChild

/-! Update the recursive caller's cursor and save the remaining
structure length before examining any bytes of the child's name. -/

namespace M0.Runtime.Node.Descendant
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Node.Property
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768

def changed (st : Bytes) (p n : PAddr) :=
  let st := write st 0xba0 8 n
  write (write st 0xe50 8 (p+4)) 0xe58 8 (n+(-4))

def trimmed (r : RegMap) (p n : PAddr) :=
  let r := (r.set 13 (p+4)).set 26 n
  (r.set 26 (n+(-4))).set 12 (n+(-4))

def readyRegs (r : RegMap) (p n : PAddr) := ((trimmed r p n).set 12 0).set 14 (p+4)

theorem trim (c : Context) {r : RegMap} (st : Bytes) (m : Memory)
    {p n : PAddr} (sp : r.get 2 = KA.sp - 0x3490) (slice : r.get 9 = KA.sp - 0x31b0)
    (ptr : r.get 21 = p) (len : r.get 23 = n) (skip : r.get 25 = 0)
    (room : 4 < n.toNat) :
    program.run c.bank atChild (frame r st m) 1 =
      some ((rv_pc% KA.nodeFind [75]), frame (trimmed r p n) (changed st p n) m) := by
  let u := ((r.set 21 p).set 23 n).set 25 0
  have hu : u = r := by simp only [u, set_known r _ _ ptr, set_known r _ _ len, set_known r _ _ skip]
  have cond : bcond .BEQ ((trimmed r p n).get 12) ((trimmed r p n).get 25) = false := by
    change bcond .BEQ (n+(-4)) (r.get 25) = false
    rw [skip,bcond,beq_eq_false_iff_ne]
    intro h
    have he := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_neg] at he
    change (n.toNat + (2^64 - 4) % (2^64)) % (2^64) = 0 at he
    omega
  conv => lhs; rw [← hu]
  rw [one Blocks.nodeFind_at67]
  simp only [sites, Blocks.nodeFind_at67, basic, Option.getD_some, u]
  rw [core (rv_pc% KA.nodeFind [68]) 13 (applyWord (· + ·) p 4),
      core (rv_pc% KA.nodeFind [69]) 26 (applyWord (· - ·) n 0),
      show applyWord (· - ·) n 0 = n by simp [applyWord_eq], applyWord_eq]
  change Early.run _ (frame ((u.set 13 (p+4)).set 26 n) st m) _ _ = _
  rw [hu,Ascii.save c 2 26 0xb70 48 (rv_pc% KA.nodeFind [70]) (by exact sp) (by decide)
        (by decide +kernel),
      core (rv_pc% KA.nodeFind [71]) 26 (applyWord (· + ·) n (-4)),
      core (rv_pc% KA.nodeFind [72]) 12 (applyWord (· + ·) (r.get 23) (-4)),len,applyWord_eq]
  change Early.run _ (frame (trimmed r p n) _ m) _ _ = _
  rw [Ascii.save c 9 13 0xe50 0 (rv_pc% KA.nodeFind [73]) (by exact slice) (by decide)
        (by decide +kernel),
      Ascii.save c 9 26 0xe50 8 (rv_pc% KA.nodeFind [74]) (by exact slice) (by decide)
        (by decide +kernel),
      branch .BEQ 12 25 0x1c false (rv_pc% KA.nodeFind [75]) cond]
  rfl

theorem atName (c : Context) {r : RegMap} (st : Bytes) (m : Memory)
    {dt : File} {pa : PAddr} {j : Nat} (post : Opened r pa dt j)
    (room : 4 < (Property.available dt j).toNat) :
    let p := address pa dt j
    let n := Property.available dt j
    program.run c.bank atChild (frame r st m) 2 =
      some ((rv_pc% KA.nodeFind [77]), frame (readyRegs r p n) (changed st p n) m) := by
  have a := trim c st m post.sp post.slice post.start post.total post.skip room
  refine Program.chain (n := 1) a ?_
  rw [one Blocks.nodeFind_at75]
  simp only [sites, Blocks.nodeFind_at75, basic, Option.getD_some]
  rw [core (rv_pc% KA.nodeFind [76]) 12 0, core (rv_pc% KA.nodeFind [77]) 14 (applyWord (· + ·) 0 (address pa dt j+4)),
      show applyWord (· + ·) 0 (address pa dt j+4) = address pa dt j+4 by simp [applyWord_eq]]
  rfl

end M0.Runtime.Node.Descendant
