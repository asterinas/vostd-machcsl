import M0.DeviceTree.Iterator.EndSave
import M0.DeviceTree.Iterator.EndPeek

/-! The direct child and end-of-children branches share twelve blocks,
including two peeks at the same still-unconsumed structure token. -/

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

def between (u : RegMap) (tok : Nat) :=
  let u := ((u.set 10 1).set 18 4).set 11 (BitVec.ofNat 64 tok)
  ((u.set 10 (u.get 9)).set 1 (PcRel.upper (rv_pc% KA.fdtChild [40]) KA.peekU32)).set 1 (rv_pc% KA.fdtChild [42])

def frontRegs (r : RegMap) (v len : PAddr) (tok : Nat) :=
  let t := firstCall (activeRegs r len)
  let t := between (peekRegs t v len tok) tok
  (peekRegs t v len tok).set 10 1

theorem testFirst (c : Context) (r : RegMap) (st : Bytes) (m : Memory)
    (v len : PAddr) (tok : Nat) :
    program.run c.bank (rv_pc% KA.fdtChild [16]) (frame (peekRegs r v len tok) st m) 1 =
      some ((rv_pc% KA.fdtChild [18]),frame ((peekRegs r v len tok).set 10 1) st m) := by
  rw [one Blocks.fdtChild_at16]
  simp only [sites,Blocks.fdtChild_at16,basic,Option.getD_some]
  rfl

theorem prepare (c : Context) (r : RegMap) (st : Bytes) (m : Memory) :
    program.run c.bank (rv_pc% KA.fdtChild [18]) (frame r st m) 1 =
      some ((rv_pc% KA.fdtChild [32]),frame (r.set 18 4) st m) := by
  rw [one Blocks.fdtChild_at18]
  simp only [sites,Blocks.fdtChild_at18,basic,Option.getD_some]
  rfl

theorem noNop (c : Context) (r : RegMap) (st : Bytes) (m : Memory)
    (v len : PAddr) (direct : Direct tok) :
    let u := ((peekRegs r v len tok).set 10 1).set 18 4
    program.run c.bank (rv_pc% KA.fdtChild [32]) (frame u st m) 1 =
      some ((rv_pc% KA.fdtChild [39]),frame (u.set 11 (BitVec.ofNat 64 tok)) st m) := by
  dsimp only
  rw [one Blocks.fdtChild_at32]
  simp only [sites,Blocks.fdtChild_at32,basic,Option.getD_some]
  rcases direct with rfl | rfl | rfl | rfl <;> rfl

theorem callSecond (c : Context) (r : RegMap) (st : Bytes) (m : Memory) (tok : Nat) :
    let u := ((r.set 10 1).set 18 4).set 11 (BitVec.ofNat 64 tok)
    program.run c.bank (rv_pc% KA.fdtChild [39]) (frame u st m) 1 =
      some (KA.peekU32,frame (between r tok) st m) := by
  dsimp only
  rw [one Blocks.fdtChild_at39]
  simp only [sites,Blocks.fdtChild_at39,basic,Option.getD_some]
  rw [core (rv_pc% KA.fdtChild [40]) 10 (applyWord (· + ·) 0 (r.get 9)),
      show applyWord (· + ·) 0 (r.get 9) = r.get 9 by simp [applyWord_eq]]
  rfl

theorem testSecond (c : Context) (r : RegMap) (st : Bytes) (m : Memory)
    (v len : PAddr) (tok : Nat) :
    program.run c.bank (rv_pc% KA.fdtChild [42]) (frame (peekRegs r v len tok) st m) 1 =
      some ((rv_pc% KA.fdtChild [44]),frame ((peekRegs r v len tok).set 10 1) st m) := by
  rw [one Blocks.fdtChild_at42]
  simp only [sites,Blocks.fdtChild_at42,basic,Option.getD_some]
  rfl

def testing (r : RegMap) (ret v len : PAddr) (tok : Nat) :=
  ((peekRegs ((activeRegs r len).set 1 ret) v len tok).set 10 1).set 18 4

theorem beforeTag (c : Context) (reader : Reader c.bank m pa dt)
    (layout : Layout sp out cursor) (args : Call r sp out cursor)
    (slice : Slice st cursor pa dt j) (active : st (cursor+72) = 0)
    (room : j+4 ≤ Fdt.word dt 36) (tag : token dt j = tok) (ok : Direct tok ∨ tok = 4) :
    program.run c.bank KA.fdtChild (frame r st m) 7 =
      some ((rv_pc% KA.fdtChild [32]),frame (testing r (rv_pc% KA.fdtChild [16]) (address pa dt j)
        (Node.Property.available dt j) tok) (spill r st sp) m) := by
  let v := address pa dt j
  let len := Node.Property.available dt j
  let stk := spill r st sp
  let a := activeRegs r len
  let b := firstCall a
  have enough : 4 ≤ len.toNat := by rw [show len.toNat = _ from available_eq reader j]; omega
  have flag : stk (cursor+72) = 0 := (spillActive layout r st).trans active
  have s := spillSlice layout slice r
  have left := Program.chain (save c m layout args slice enough) (activeCheck c m layout args flag len)
  have first := peek c reader layout (r := b) (by exact args.slice)
    (by change (rv_pc% KA.fdtChild [16]).toNat % 2 = 0; decide +kernel) s room tag ok
  have showRegs : ((peekRegs b v len tok).set 10 1).set 18 4 =
      testing r (rv_pc% KA.fdtChild [16]) v len tok := by
    funext i
    simp only [testing,b,a,firstCall,peekRegs,lengthRegs,RegMap.set]
    by_cases h1 : i = 1
    · subst i; simp
    by_cases h10 : i = 10
    · subst i; simp
    simp only [h1,h10,ite_false]
  rw [← showRegs]
  exact Program.chain left <| Program.chain (callFirst c a stk m) <| Program.chain first <|
    Program.chain (testFirst c b stk m v len tok) (prepare c _ stk m)

theorem afterTag (c : Context) (reader : Reader c.bank m pa dt)
    (layout : Layout sp out cursor) (args : Call r sp out cursor)
    (slice : Slice st cursor pa dt j) (room : j+4 ≤ Fdt.word dt 36)
    (tag : token dt j = tok) (direct : Direct tok) (ret : PAddr) :
    program.run c.bank (rv_pc% KA.fdtChild [32])
      (frame (testing r ret (address pa dt j) (Node.Property.available dt j) tok) st m) 5 =
      some ((rv_pc% KA.fdtChild [44]),
        frame (frontRegs r (address pa dt j) (Node.Property.available dt j) tok) st m) := by
  let v := address pa dt j
  let len := Node.Property.available dt j
  let b := (activeRegs r len).set 1 ret
  let d := peekRegs b v len tok
  let e := between d tok
  have second := peek c reader layout (r := e) (by exact args.slice)
    (by change (rv_pc% KA.fdtChild [42]).toNat % 2 = 0; decide +kernel) slice room tag (.inl direct)
  have same : (peekRegs e v len tok).set 10 1 = frontRegs r v len tok := by
    funext i
    simp only [frontRegs,e,d,b,between,firstCall,peekRegs,lengthRegs,RegMap.set]
    by_cases h1 : i = 1
    · subst i; simp
    by_cases h10 : i = 10
    · subst i; simp
    simp only [h1,h10,ite_false]
  rw [← same]
  exact Program.chain (noNop c b st m v len direct) <| Program.chain (callSecond c d st m tok) <|
    Program.chain second (testSecond c e st m v len tok)

end M0.Runtime.Iterator
