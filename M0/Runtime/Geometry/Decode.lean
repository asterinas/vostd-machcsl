import M0.Runtime.Geometry.BigEndian

/-! Execute the arithmetic portion of the linked FDT u64 reader
with eight arbitrary bytes. The return PC, byte cursor and all
callee-saved registers are tracked separately. -/

namespace M0.Runtime.Geometry.Decode
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions
open M0.Runtime.Geometry.BigEndian

set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

def pc (n : Nat) := KA.fdtU64 + BitVec.ofNat 64 n
def ops : List Site := rv_sites% KA.snapshot [(rv_pc% KA.fdtU64 [12]),(rv_pc% KA.fdtU64 [53])]
def preserved : List Reg := [2,3,8,9,18,19,20,21,22,23,24,25,26,27]
def snapshot (r : RegMap) := preserved.map r.get
def loaded (r : RegMap) (x : Eight) :=
  let r := (((r.set 11 (u x.f)).set 14 (u x.b)).set 15 (u x.a)).set 16 (u x.c)
  (((r.set 17 (u x.d)).set 5 (u x.e)).set 6 (u x.g)).set 7 (u x.h)

private def sh (x : Addr) (i : Nat) := withWord x (fun y => y <<< i)
private def shr (x : Addr) (i : Nat) := withWord x (fun y => y >>> i)
private def join (x y : Addr) := applyWord (· ||| ·) x y
private def bits (x y : Addr) := applyWord (· &&& ·) x y
private def part (a b c d : BitVec 8) :=
  join (join (sh (u d) 24) (sh (u c) 16)) (join (sh (u b) 8) (u a))
private def result (x : Eight) :=
  let lo := part x.a x.b x.c x.d
  let hi := part x.e x.f x.g x.h
  let y := join (sh hi 32) lo
  let xy := join (join (bits (shr y 8) 0xff000000) (bits (shr y 24) 0xff0000))
    (join (sh (u x.g) 8) (srliw hi))
  let zw := join (join (sh (bits lo 0xff00) 40) (sh (u x.a) 56))
    (join (sh (bits y 0xff0000) 24) (sh (srliw y) 32))
  join xy zw

private theorem result_eq (x : Eight) : result x = x.value := by
  simp only [result,part,join,bits,sh,shr,applyWord_eq,withWord_eq]
  rw [← x.decoded]
  rfl

private def inspect (r : RegMap) (x : Eight) (m : Memory) (q : Option (Addr × State)) : Prop :=
  match q with
  | some (pf,s) =>
    if checkWord pf (pc 0xac) then
      s.regs.get 11 = x.value ∧ s.regs.get 12 = r.get 12 - 8 ∧
      s.regs.get 13 = r.get 13 + 8 ∧ s.regs.get 1 = r.get 1 ∧ s.regs.get 10 = r.get 10 ∧
      snapshot s.regs = snapshot r ∧ s.mem = m
    else False
  | none => False

private theorem computed (r : RegMap) (x : Eight) (m : Memory) (bank : RamBank) :
    inspect r x m (Early.run (pc 0x2a) ⟨loaded r x,m⟩ ops bank) =
      (result x = x.value ∧ applyWord (· + ·) (r.get 12) (-8) = r.get 12 - 8 ∧
      applyWord (· + ·) (r.get 13) 8 = r.get 13 + 8 ∧ r.get 1 = r.get 1 ∧ r.get 10 = r.get 10 ∧
      snapshot r = snapshot r ∧ m = m) := by kernel_rfl

theorem execute (r : RegMap) (x : Eight) (m : Memory) (bank : RamBank) :
    ∃ q, Early.run (pc 0x2a) ⟨loaded r x,m⟩ ops bank = some (pc 0xac,⟨q,m⟩) ∧
      q.get 11 = x.value ∧ q.get 12 = r.get 12 - 8 ∧ q.get 13 = r.get 13 + 8 ∧
      q.get 1 = r.get 1 ∧ q.get 10 = r.get 10 ∧ snapshot q = snapshot r := by
  have test := computed r x m bank
  rw [result_eq,applyWord_eq,applyWord_eq,← BitVec.sub_eq_add_neg] at test
  have ok := Eq.mpr test ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold inspect at ok
  split at ok
  case h_2 => contradiction
  rename_i pf s eq
  split at ok
  case isFalse => contradiction
  rename_i he
  obtain rfl := (checkWord_eq _ _).mp he
  obtain ⟨q,v⟩ := s
  obtain ⟨a,b,c,d,e,f,g⟩ := ok
  change v = m at g
  subst v
  exact ⟨q,eq,a,b,c,d,e,f⟩

end M0.Runtime.Geometry.Decode
