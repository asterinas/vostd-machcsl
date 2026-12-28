import M0.DeviceTree.Iterator.EndLayout

/-! Common epilogue. The child result and the exhaustion marker are
stored in the caller's frame, above all five saved registers. -/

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

structure Spills (r : RegMap) (st : Bytes) (sp : Nat) : Prop where
  ra : Early.read st (sp-64+56) 8 = r.get 1
  s0 : Early.read st (sp-64+48) 8 = r.get 8
  s1 : Early.read st (sp-64+40) 8 = r.get 9
  s2 : Early.read st (sp-64+32) 8 = r.get 18
  s3 : Early.read st (sp-64+24) 8 = r.get 19

def restored (u r : RegMap) (sp : Nat) :=
  let u := (u.set 1 (r.get 1)).set 8 (r.get 8)
  let u := (u.set 9 (r.get 9)).set 18 (r.get 18)
  (u.set 19 (r.get 19)).set 2 (addr sp)

theorem pop (c : Context) (m : Memory) (layout : Layout sp out cursor)
    (stack : u.get 2 = addr (sp-64)) (even : (r.get 1).toNat % 2 = 0)
    (saved : Spills r st sp) :
    program.run c.bank (KA.fdtChild+0xc8) (frame u st m) 1 =
      some (r.get 1,frame (restored u r sp) st m) := by
  have al := layout.aligned
  have low := layout.low
  have fit := layout.outFits
  have before := layout.beforeOut
  have aligned : (sp-64)%8 = 0 := by omega
  have top : applyWord (· + ·) (u.get 2) 64 = addr sp := by
    rw [applyWord_eq,stack]
    exact (Stack.plus (sp-64) 64).trans (congrArg addr (Nat.sub_add_cancel low))
  rw [one Blocks.b99]
  simp only [sites,Blocks.b99,basic,Option.getD_some]
  rw [Ascii.restoreAt c 1 (sp-64) 56 (KA.fdtChild+0xca) (r.get 1)
        stack aligned (by omega) saved.ra,
      Ascii.restoreAt c 8 (sp-64) 48 (KA.fdtChild+0xcc) (r.get 8)
        (by exact stack) aligned (by omega) saved.s0,
      Ascii.restoreAt c 9 (sp-64) 40 (KA.fdtChild+0xce) (r.get 9)
        (by exact stack) aligned (by omega) saved.s1,
      Ascii.restoreAt c 18 (sp-64) 32 (KA.fdtChild+0xd0) (r.get 18)
        (by exact stack) aligned (by omega) saved.s2,
      Ascii.restoreAt c 19 (sp-64) 24 (KA.fdtChild+0xd2) (r.get 19)
        (by exact stack) aligned (by omega) saved.s3,
      core (KA.fdtChild+0xd4) 2 (applyWord (· + ·) (u.get 2) 64),top]
  have ret : withWord (r.get 1) (fun x => jumpPc (x + 0#64)) = r.get 1 := by
    rw [withWord_eq,BitVec.add_zero,Ascii.jump_eq even]
  conv => rhs; arg 1; arg 1; rw [← ret]
  rfl

def stopped (st : Bytes) (out cursor : Nat) := write (write st (cursor+72) 1 1) out 8 0

theorem mark (c : Context) (m : Memory) (st : Bytes) (layout : Layout sp out cursor)
    (buf : u.get 8 = addr out) (ptr : u.get 9 = addr cursor) (bit : u.get 10 = 1) :
    program.run c.bank (KA.fdtChild+0xc0) (frame u st m) 1 =
      some (KA.fdtChild+0xc8,frame u (stopped st out cursor) m) := by
  have e : effective u 9 72 = addr (cursor+72) := by
    rw [effective,ptr]
    exact Stack.plus cursor 72
  obtain ⟨l,co,idx⟩ := flagSlot layout
  rw [one Blocks.b98]
  simp only [sites,Blocks.b98,basic,Option.getD_some]
  rw [stackStore c .sb 9 10 72 (addr (cursor+72)) (KA.fdtChild+0xc4) (cursor+72) e
        (hl := l) (hc := co) (ho := idx),bit,
      Ascii.saveAt c 8 0 out 0 (KA.fdtChild+0xc8) buf layout.dest layout.outFits]
  rfl

theorem endSpills (layout : Layout sp out cursor) (r : RegMap) (st : Bytes) :
    Spills r (stopped (spill r st sp) out cursor) sp := by
  have := layout.low
  have := layout.beforeCursor
  have := layout.beforeOut
  constructor <;> simp (disch := omega) only [stopped,spill,Node.Property.stack,read_away,read_write]

end M0.Runtime.Iterator
