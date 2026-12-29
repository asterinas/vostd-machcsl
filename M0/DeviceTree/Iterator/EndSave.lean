import M0.DeviceTree.Iterator.EndLayout

/-! Check the remaining byte count, then test the stop byte before
the first call to the peek helper. -/

namespace M0.Runtime.Iterator
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites read_write read_away)
open M0.Runtime.Node.Property (Slice Reader address token available available_eq loadSlot)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable [win : Stack.Window]
variable {r u : RegMap} {st : Bytes} {m : Memory} {pa : PAddr} {dt : File}
  {sp out cursor j tok : Nat}

def savedRegs (r : RegMap) (len : PAddr) :=
  (((Node.Property.push r).set 9 (r.get 11)).set 11 len).set 8 (r.get 10)

def activeRegs (r : RegMap) (len : PAddr) := ((savedRegs r len).set 10 0).set 10 0

theorem save (c : Context) (m : Memory) (layout : Layout sp out cursor)
    (args : Call r sp out cursor) (slice : Slice st cursor pa dt j)
    (enough : 4 ≤ (Node.Property.available dt j).toNat) :
    program.run c.bank KA.fdtChild (frame r st m) 1 =
      some ((rv_pc% KA.fdtChild [10]),frame (savedRegs r (Node.Property.available dt j)) (spill r st sp) m) := by
  have up := layout.beforeCursor
  have low := layout.low
  have hi := layout.fits
  have al := layout.aligned
  have align : (sp-64)%8 = 0 := by omega
  have top : applyWord (· + ·) (r.get 2) (-0x40) = r.get 2 - 64 := by
    rw [applyWord_eq, BitVec.sub_eq_add_neg]
  have stack : (Node.Property.push r).get 2 = addr (sp-64) :=
    Node.Property.pushed (by rw [Nat.sub_add_cancel low]; exact args.stack)
  have len := (spillSlice layout slice r).len
  have cond : bcond .BEQ ((savedRegs r (Node.Property.available dt j)).get 11)
      ((savedRegs r (Node.Property.available dt j)).get 0) = false := by
    change bcond .BEQ (Node.Property.available dt j) 0 = false
    apply beq_eq_false_iff_ne.mpr
    intro he
    rw [he] at enough
    exact (by decide : ¬ 4 ≤ (0#64).toNat) enough
  rw [one Blocks.fdtChild_at0]
  simp only [sites,Blocks.fdtChild_at0,basic,Option.getD_some]
  rw [core (rv_pc% KA.fdtChild [1]) 2 (applyWord (· + ·) (r.get 2) (-0x40)),top]
  change Early.run _ (frame (Node.Property.push r) st m) _ _ = _
  rw [Ascii.saveAt c 2 1 (sp-64) 56 (rv_pc% KA.fdtChild [2]) stack align (by omega),
      Ascii.saveAt c 2 8 (sp-64) 48 (rv_pc% KA.fdtChild [3]) stack align (by omega),
      Ascii.saveAt c 2 9 (sp-64) 40 (rv_pc% KA.fdtChild [4]) stack align (by omega),
      Ascii.saveAt c 2 18 (sp-64) 32 (rv_pc% KA.fdtChild [5]) stack align (by omega),
      Ascii.saveAt c 2 19 (sp-64) 24 (rv_pc% KA.fdtChild [6]) stack align (by omega)]
  change Early.run _ (frame (Node.Property.push r) (spill r st sp) m) _ _ = _
  rw [core (rv_pc% KA.fdtChild [7]) 9 (applyWord (· + ·) 0 (r.get 11)),
      show applyWord (· + ·) 0 (r.get 11) = r.get 11 by simp [applyWord_eq],
      loadSlot c 11 11 cursor 8 (rv_pc% KA.fdtChild [8]) _ (by exact args.slice) layout.source (by omega) len,
      core (rv_pc% KA.fdtChild [9]) 8 (applyWord (· + ·) 0 (r.get 10)),
      show applyWord (· + ·) 0 (r.get 10) = r.get 10 by simp [applyWord_eq]]
  change Early.run _ (frame (savedRegs r (Node.Property.available dt j)) _ m) _ _ = _
  rw [branch .BEQ 11 0 0xb2 false (rv_pc% KA.fdtChild [10]) cond]
  rfl

theorem activeCheck (c : Context) (m : Memory) (layout : Layout sp out cursor)
    (args : Call r sp out cursor) (active : st (cursor+72) = 0) (len : PAddr) :
    program.run c.bank (rv_pc% KA.fdtChild [10]) (frame (savedRegs r len) st m) 1 =
      some ((rv_pc% KA.fdtChild [13]),frame (activeRegs r len) st m) := by
  have e : effective (savedRegs r len) 9 72 = addr (cursor+72) := by
    change r.get 11 + BitVec.ofNat 64 72 = _
    rw [args.slice,Stack.plus]
  rw [one Blocks.fdtChild_at10]
  simp only [sites,Blocks.fdtChild_at10,basic,Option.getD_some]
  rw [byteLoad false 10 9 72 (rv_pc% KA.fdtChild [11]) (flagByte c layout active m) e]
  rfl

def firstCall (r : RegMap) :=
  ((r.set 10 (r.get 9)).set 1 (PcRel.upper (rv_pc% KA.fdtChild [14]) KA.peekU32)).set 1 (rv_pc% KA.fdtChild [16])

theorem callFirst (c : Context) (r : RegMap) (st : Bytes) (m : Memory) :
    program.run c.bank (rv_pc% KA.fdtChild [13]) (frame r st m) 1 =
      some (KA.peekU32,frame (firstCall r) st m) := by
  rw [one Blocks.fdtChild_at13]
  simp only [sites,Blocks.fdtChild_at13,basic,Option.getD_some]
  rw [core (rv_pc% KA.fdtChild [14]) 10 (applyWord (· + ·) 0 (r.get 9)),
      show applyWord (· + ·) 0 (r.get 9) = r.get 9 by simp [applyWord_eq]]
  rfl

end M0.Runtime.Iterator
