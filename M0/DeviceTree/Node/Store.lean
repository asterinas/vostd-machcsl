import M0.DeviceTree.Node.Next
import M0.DeviceTree.Node.NamePop

/-! Commit the two property slices, restore the four spills, and
return to an arbitrary even caller address. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Node.Utf8
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def packet (st : Bytes) (out : Nat) (name n payload len : PAddr) :=
  let st := write st out 8 name
  let st := write st (out+8) 8 n
  let st := write st (out+16) 8 payload
  write st (out+24) 8 len

section
variable [win : Runtime.Stack.Window]

def restored (u r : RegMap) (base : Nat) :=
  let u := (u.set 1 (r.get 1)).set 8 (r.get 8)
  let u := (u.set 9 (r.get 9)).set 18 (r.get 18)
  u.set 2 (Runtime.Stack.addr (base+64))

structure Spills (r : RegMap) (st : Bytes) (base : Nat) : Prop where
  ra : read st (base+56) 8 = r.get 1
  s0 : read st (base+48) 8 = r.get 8
  s1 : read st (base+40) 8 = r.get 9
  s2 : read st (base+32) 8 = r.get 18

theorem pop (c : Runtime.Stack.Context) {base out dst : Nat} (layout : Layout base out dst) {r u : RegMap}
    {st : Bytes} (m : Memory) (sp : u.get 2 = Runtime.Stack.addr base) (buf : u.get 8 = Runtime.Stack.addr out)
    (even : (r.get 1).toNat % 2 = 0) (spill : Spills r st base) :
    program.run c.bank (rv_pc% KA.nodeProperty [86]) (Runtime.Stack.frame u st m) 1 =
      some (r.get 1, Runtime.Stack.frame (restored u r base)
        (packet st out (u.get 10) (u.get 11) (u.get 18) (u.get 9)) m) := by
  have := layout.beforeOut
  have := layout.outFits
  let t := packet st out (u.get 10) (u.get 11) (u.get 18) (u.get 9)
  have saved : Spills r t base := by
    constructor <;> simp (disch := omega) only [t, packet, read_other, spill.ra, spill.s0,
      spill.s1, spill.s2]
  have top : applyWord (· + ·) (u.get 2) 64 = Runtime.Stack.addr (base+64) := by
    rw [applyWord_eq, sp]
    exact Runtime.Stack.plus base 64
  rw [one Blocks.nodeProperty_at86]
  simp only [sites, Blocks.nodeProperty_at86, basic, Option.getD_some]
  rw [Ascii.saveAt c 8 10 out 0 (rv_pc% KA.nodeProperty [87]) buf layout.output (by omega),
      Ascii.saveAt c 8 11 out 8 (rv_pc% KA.nodeProperty [88]) buf layout.output (by omega),
      Ascii.saveAt c 8 18 out 16 (rv_pc% KA.nodeProperty [89]) buf layout.output (by omega),
      Ascii.saveAt c 8 9 out 24 (rv_pc% KA.nodeProperty [90]) buf layout.output (by omega)]
  change Early.run _ (Runtime.Stack.frame u t m) _ _ = _
  rw [Ascii.restoreAt c 1 base 56 (rv_pc% KA.nodeProperty [91]) (r.get 1) sp layout.aligned
        (by omega) saved.ra,
      Ascii.restoreAt c 8 base 48 (rv_pc% KA.nodeProperty [92]) (r.get 8)
        (by exact sp) layout.aligned (by omega) saved.s0,
      Ascii.restoreAt c 9 base 40 (rv_pc% KA.nodeProperty [93]) (r.get 9)
        (by exact sp) layout.aligned (by omega) saved.s1,
      Ascii.restoreAt c 18 base 32 (rv_pc% KA.nodeProperty [94]) (r.get 18)
        (by exact sp) layout.aligned (by omega) saved.s2,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [95]) 2 (applyWord (· + ·) (u.get 2) 64), top]
  have ret : withWord (r.get 1) (fun x => jumpPc (x + 0#64)) = r.get 1 := by
    rw [withWord_eq, BitVec.add_zero, Ascii.jump_eq even]
  conv => rhs; arg 1; arg 1; rw [← ret]
  rfl
end

end M0.Runtime.Node.Property
