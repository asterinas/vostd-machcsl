import M0.DeviceTree.Iterator.EndLayout

/-! The two-block `peek_u32` helper returns the next tag in a1 without
advancing the cursor. It is called at two distinct return addresses. -/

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

/-- DTB tokens other than NOP, which is handled by a different branch. -/
def Direct (tok : Nat) : Prop := tok = 1 ∨ tok = 2 ∨ tok = 3 ∨ tok = 9

def lengthRegs (r : RegMap) (len : PAddr) := (r.set 11 len).set 12 4

def peekRegs (r : RegMap) (v len : PAddr) (tok : Nat) :=
  let t := BitVec.ofNat 64 tok
  let a := ((lengthRegs r len).set 10 v).set 11 0
  let a := ((a.set 12 t).set 13 0).set 10 0
  let a := ((a.set 12 t).set 11 0).set 10 0
  let a := ((a.set 13 0).set 11 t).set 10 0
  (a.set 11 t).set 10 1

theorem peekBound (c : Context) {len : PAddr} (m : Memory)
    (layout : Layout sp out cursor) (input : r.get 10 = addr cursor)
    (lenWord : Early.read st (cursor+8) 8 = len) (enough : 4 ≤ len.toNat) :
    program.run c.bank KA.peekU32 (frame r st m) 1 =
      some ((rv_pc% KA.peekU32 [3]),frame (lengthRegs r len) st m) := by
  have := layout.fits
  have cond : bcond .BLTU ((lengthRegs r len).get 11) ((lengthRegs r len).get 12) = false := by
    change bcond .BLTU len 4 = false
    simp only [bcond, BitVec.ult, decide_eq_false_iff_not]
    exact Nat.not_lt.mpr enough
  rw [one Blocks.peekU32_at0]
  simp only [sites,Blocks.peekU32_at0,basic,Option.getD_some]
  rw [loadSlot c 10 11 cursor 8 (rv_pc% KA.peekU32 [1]) len input layout.source (by omega) lenWord,
      core (rv_pc% KA.peekU32 [2]) 12 4]
  change Early.run _ (frame (lengthRegs r len) _ m) _ _ = _
  rw [branch .BLTU 11 12 0x2c false (rv_pc% KA.peekU32 [3]) cond]
  rfl

theorem peekBytes (c : Context) {v : PAddr} (len : PAddr)
    (layout : Layout sp out cursor) (input : r.get 10 = addr cursor)
    (even : (r.get 1).toNat % 2 = 0)
    (ptr : Early.read st cursor 8 = v)
    (tag : Node.Tag c.bank st m v tok) (direct : Direct tok ∨ tok = 4) :
    program.run c.bank (rv_pc% KA.peekU32 [3]) (frame (lengthRegs r len) st m) 1 =
      some (r.get 1,frame (peekRegs r v len tok) st m) := by
  have := layout.fits
  rw [one Blocks.peekU32_at3]
  simp only [sites,Blocks.peekU32_at3,basic,Option.getD_some]
  rw [loadSlot c 10 10 cursor 0 (rv_pc% KA.peekU32 [4]) v (by exact input) layout.source (by omega) ptr,
      byteLoad false 11 10 2 (rv_pc% KA.peekU32 [5]) tag.b2,
      byteLoad true 12 10 3 (rv_pc% KA.peekU32 [6]) tag.lo,
      byteLoad false 13 10 0 (rv_pc% KA.peekU32 [7]) tag.hi,
      byteLoad false 10 10 1 (rv_pc% KA.peekU32 [8]) tag.b1]
  rw [core (rv_pc% KA.peekU32 [9]) 12 (BitVec.ofNat 64 tok) (ok := by
        intro mem
        rcases direct with (rfl | rfl | rfl | rfl) | rfl <;> kernel_rfl),
      core (rv_pc% KA.peekU32 [10]) 11 0,
      core (rv_pc% KA.peekU32 [11]) 10 0,
      core (rv_pc% KA.peekU32 [12]) 13 0,
      core (rv_pc% KA.peekU32 [13]) 11 (applyWord (· ||| ·) 0 (BitVec.ofNat 64 tok)),
      show applyWord (· ||| ·) 0 (BitVec.ofNat 64 tok) = (BitVec.ofNat 64 tok) by simp [applyWord_eq],
      core (rv_pc% KA.peekU32 [14]) 10 0,
      core (rv_pc% KA.peekU32 [15]) 11 (applyWord (· ||| ·) (BitVec.ofNat 64 tok) 0),
      show applyWord (· ||| ·) (BitVec.ofNat 64 tok) 0 = (BitVec.ofNat 64 tok) by simp [applyWord_eq],
      core (rv_pc% KA.peekU32 [16]) 10 1]
  have ret : withWord (r.get 1) (fun x => jumpPc (x + 0#64)) = r.get 1 := by
    rw [withWord_eq, BitVec.add_zero, Ascii.jump_eq even]
  conv => rhs; arg 1; arg 1; rw [← ret]
  rcases direct with (rfl | rfl | rfl | rfl) | rfl <;> rfl

theorem peek (c : Context) (reader : Reader c.bank m pa dt)
    (layout : Layout sp out cursor) (input : r.get 10 = addr cursor)
    (even : (r.get 1).toNat % 2 = 0)
    (slice : Slice st cursor pa dt j) (room : j+4 ≤ Fdt.word dt 36)
    (tag : token dt j = tok) (direct : Direct tok ∨ tok = 4) :
    program.run c.bank KA.peekU32 (frame r st m) 2 =
      some (r.get 1,frame (peekRegs r (address pa dt j) (Node.Property.available dt j) tok) st m) := by
  have enough : 4 ≤ (Node.Property.available dt j).toNat := by rw [available_eq reader]; omega
  have small : tok < 256 := by unfold Direct at direct; omega
  exact Program.chain (peekBound c m layout input slice.len enough)
    (peekBytes c _ layout input even slice.ptr (reader.tag room tag small st) direct)

end M0.Runtime.Iterator
