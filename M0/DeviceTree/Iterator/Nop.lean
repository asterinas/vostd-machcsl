import M0.DeviceTree.Iterator.EndFront

/-! A NOP advances the two words of the slice and returns to the same
tag test. The old cursor contents and scratch registers are dead. -/
namespace M0.Runtime.Iterator
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites read_write read_away)
open M0.Runtime.Node.Property (Slice Reader address token available_eq loadSlot)

set_option maxHeartbeats 450000
set_option maxRecDepth 16384

variable [win : Stack.Window]
variable {r u : RegMap} {st : Bytes} {m : Memory} {pa : PAddr} {dt : File}
  {sp out cursor j tok : Nat}


namespace Nop
open Node.Property (addr_add)

def replace (st : Bytes) (cursor : Nat) (v len : PAddr) :=
  write (write st cursor 8 v) (cursor+8) 8 len

omit win in
theorem replaced (st : Bytes) (cursor : Nat) (pa : PAddr) (dt : File) (j : Nat) :
    Slice (replace st cursor (address pa dt j) (Node.Property.available dt j)) cursor pa dt j := by
  constructor <;> simp (disch := omega) only [replace,read_away,read_write]

theorem test (c : Context) (r : RegMap) (st : Bytes) (m : Memory)
    (ret v len : PAddr) :
    let u := testing r ret v len 4
    program.run c.bank (rv_pc% KA.fdtChild [32]) (frame u st m) 1 =
      some ((rv_pc% KA.fdtChild [34]),frame (u.set 11 4) st m) := by
  dsimp only
  rw [one Blocks.fdtChild_at32]
  simp only [sites,Blocks.fdtChild_at32,basic,Option.getD_some]
  kernel_rfl

theorem size (c : Context) (m : Memory) (layout : Layout sp out cursor)
    (base : r.get 9 = addr cursor) (four : r.get 18 = 4)
    (s : Slice st cursor pa dt j) (enough : 4 ≤ (Node.Property.available dt j).toNat) :
    program.run c.bank (rv_pc% KA.fdtChild [34]) (frame r st m) 1 =
      some ((rv_pc% KA.fdtChild [36]),frame (r.set 10 (Node.Property.available dt j)) st m) := by
  have := layout.fits
  let u := r.set 10 (Node.Property.available dt j)
  have cond : bcond .BLTU (u.get 10) (u.get 18) = false := by
    change bcond .BLTU (Node.Property.available dt j) (r.get 18) = false
    rw [four]
    simp only [bcond, BitVec.ult, decide_eq_false_iff_not]
    exact Nat.not_lt.mpr enough
  rw [one Blocks.fdtChild_at34]
  simp only [sites,Blocks.fdtChild_at34,basic,Option.getD_some]
  rw [loadSlot c 9 10 cursor 8 (rv_pc% KA.fdtChild [35]) (Node.Property.available dt j) base layout.source (by omega) s.len,
    branch .BLTU 10 18 (-0x28) false (rv_pc% KA.fdtChild [36]) cond]
  rfl

theorem ptr (c : Context) (m : Memory) (layout : Layout sp out cursor)
    (base : r.get 9 = addr cursor) (s : Slice st cursor pa dt j) :
    program.run c.bank (rv_pc% KA.fdtChild [36]) (frame r st m) 1 =
      some ((rv_pc% KA.fdtChild [21]),frame ((r.set 11 (address pa dt j)).set 11 (address pa dt (j+4))) st m) := by
  have := layout.fits
  rw [one Blocks.fdtChild_at36]
  simp only [sites,Blocks.fdtChild_at36,basic,Option.getD_some]
  rw [loadSlot c 9 11 cursor 0 (rv_pc% KA.fdtChild [37]) (address pa dt j) base layout.source (by omega) s.ptr,
    core (rv_pc% KA.fdtChild [38]) 11 (applyWord (· + ·) (address pa dt j) 4),applyWord_eq,
    show address pa dt j + 4 = _ from addr_add pa dt j 4]
  rfl

def call (r : RegMap) (len : PAddr) :=
  let u := (((r.set 12 len).set 10 0).set 10 (-1)).set 10 len
  ((u.set 10 (u.get 9)).set 1 (PcRel.upper (rv_pc% KA.fdtChild [28]) KA.peekU32)).set 1 (rv_pc% KA.fdtChild [30])

private theorem simple {bank : RamBank} {i : Site} {ops : List Site} {pc : PAddr}
    (npc : PAddr) (d : Reg) (v : RegMap → PAddr)
    (hp : pc = i.pc := by kernel_rfl)
    (ok : ∀ (u : RegMap) mem, i.act.run i.pc (i.row.npc i.pc) ⟨u, mem⟩ bank =
      some (npc, ⟨u.set d (v u), mem⟩) := by intro u mem; kernel_rfl) :
    Early.run pc (frame r st m) (i :: ops) bank =
      Early.run npc (frame (r.set d (v r)) st m) ops bank :=
  core npc d (v r) hp (ok r)

theorem advance (c : Context) (layout : Layout sp out cursor)
    (base : r.get 9 = addr cursor) (enough : 4 ≤ (r.get 10).toNat) :
    let len := r.get 10 + (-4)
    program.run c.bank (rv_pc% KA.fdtChild [21]) (frame r st m) 1 =
      some (KA.peekU32,frame (call r len) (replace st cursor (r.get 11) len) m) := by
  dsimp only
  have := layout.fits
  let len := r.get 10 + (-4)
  have notLess : (r.get 10).ult len = false := by
    have h : (4 : PAddr) ≤ r.get 10 := enough
    rw [BitVec.ult_eq_decide,show len = r.get 10 - 4 by rw [BitVec.sub_eq_add_neg],
      BitVec.toNat_sub_of_le h]
    exact decide_eq_false (by omega)
  rw [one Blocks.fdtChild_at21]
  simp only [sites,Blocks.fdtChild_at21,basic,Option.getD_some]
  rw [core (rv_pc% KA.fdtChild [22]) 12 (applyWord (· + ·) (r.get 10) (-4)),applyWord_eq,
    simple (rv_pc% KA.fdtChild [23]) 10 (fun u => if (u.get 10).ult (u.get 12) then 1 else 0),
    show (r.set 12 len).get 10 = r.get 10 by rfl, show (r.set 12 len).get 12 = len by rfl,notLess,
    ite_eq_right (by decide : ¬ false = true)]
  rw [
    core (rv_pc% KA.fdtChild [24]) 10 (-1),
    simple (rv_pc% KA.fdtChild [25]) 10 (fun u => applyWord (· &&& ·) (u.get 10) (u.get 12)),
    show (((r.set 12 len).set 10 0).set 10 (-1)).get 10 = -1 by rfl,
    show (((r.set 12 len).set 10 0).set 10 (-1)).get 12 = len by rfl,
    show applyWord (· &&& ·) (-1) len = len by rw [applyWord_eq]; exact BitVec.allOnes_and (x := len)]
  rw [
    Ascii.saveAt c 9 11 cursor 0 (rv_pc% KA.fdtChild [26]) (by exact base) layout.source (by omega),
    Ascii.saveAt c 9 10 cursor 8 (rv_pc% KA.fdtChild [27]) (by exact base) layout.source (by omega),
    core (rv_pc% KA.fdtChild [28]) 10 (applyWord (· + ·) 0 (r.get 9)),show applyWord (· + ·) 0 (r.get 9) = r.get 9 by simp [applyWord_eq]]
  rfl

theorem retried (c : Context) (r : RegMap) (st : Bytes) (m : Memory)
    (v len : PAddr) (tok : Nat) :
    program.run c.bank (rv_pc% KA.fdtChild [30]) (frame (peekRegs r v len tok) st m) 1 =
      some ((rv_pc% KA.fdtChild [32]),frame ((peekRegs r v len tok).set 10 1) st m) := by
  rw [one Blocks.fdtChild_at30]
  simp only [sites,Blocks.fdtChild_at30,basic,Option.getD_some]
  rfl

def retry (r : RegMap) (ret v len v' len' : PAddr) :=
  call ((((testing r ret v len 4).set 11 4).set 10 len).set 11 v |>.set 11 v') len'

omit win in
private theorem retryRegs (r : RegMap) (ret v len v' len' : PAddr) (tok : Nat) :
    (peekRegs (retry r ret v len v' len') v' len' tok).set 10 1 =
      testing r (rv_pc% KA.fdtChild [30]) v' len' tok := by
  funext i
  simp only [testing,retry,call,peekRegs,lengthRegs,activeRegs,savedRegs,RegMap.set]
  by_cases a : i = 1
  · subst i; simp
  by_cases b : i = 10
  · subst i; simp
  by_cases d : i = 11
  · subst i; simp
  by_cases e : i = 12
  · subst i; simp
  by_cases f : i = 13
  · subst i; simp
  by_cases g : i = 18
  · subst i; simp
  simp only [a,b,d,e,f,g,ite_false]

theorem step (c : Context) (reader : Reader c.bank m pa dt)
    (layout : Layout sp out cursor) (args : Call r sp out cursor)
    (slice : Slice st cursor pa dt j) (ret : PAddr)
    (room : j+4+4 ≤ Fdt.word dt 36) (tag : token dt (j+4) = tok) (ok : Direct tok ∨ tok = 4) :
    let v' := address pa dt (j+4)
    let len' := Node.Property.available dt (j+4)
    program.run c.bank (rv_pc% KA.fdtChild [32])
      (frame (testing r ret (address pa dt j) (Node.Property.available dt j) 4) st m) 7 =
      some ((rv_pc% KA.fdtChild [32]),frame (testing r (rv_pc% KA.fdtChild [30]) v' len' tok)
        (replace st cursor v' len') m) := by
  let v := address pa dt j
  let len := Node.Property.available dt j
  let v' := address pa dt (j+4)
  let len' := Node.Property.available dt (j+4)
  let a := (testing r ret v len 4).set 11 4
  let b := a.set 10 len
  let d := (b.set 11 v).set 11 v'
  have enough : 4 ≤ len.toNat := by rw [show len.toNat = _ from available_eq reader j]; omega
  have sub : d.get 10 + (-4) = len' := by
    change len + (-4) = len'
    rw [← BitVec.sub_eq_add_neg]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (show (4 : PAddr) ≤ len from enough),
      show len.toNat = _ from available_eq reader j,show len'.toNat = _ from available_eq reader (j+4)]
    change _ - 4 = _
    omega
  have left := Program.chain (test c r st m ret v len) <| Program.chain
    (size c m layout (r := a) (by exact args.slice) rfl slice enough)
    (ptr c m layout (r := b) (by exact args.slice) slice)
  have jump := advance (r := d) (st := st) (m := m) c layout (by exact args.slice) enough
  dsimp only at jump
  rw [sub] at jump
  let u := retry r ret v len v' len'
  let stk := replace st cursor v' len'
  have read := peek (r := u) c reader layout (by exact args.slice)
    (by change (rv_pc% KA.fdtChild [30]).toNat % 2 = 0; decide +kernel)
    (replaced st cursor pa dt (j+4)) room tag ok
  have right := Program.chain read (retried c u stk m v' len' tok)
  dsimp only
  rw [← retryRegs r ret v len v' len' tok]
  exact Program.chain left (Program.chain jump right)

end Nop
end M0.Runtime.Iterator
