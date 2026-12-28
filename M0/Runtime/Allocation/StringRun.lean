import M0.Runtime.Allocation.StringTrim

/-! A nonempty, singly NUL-terminated ASCII property returns the same
pointer and length excluding the terminator. This proof includes the
linked UTF-8 validator, both backwards loads and the indirect return. -/

namespace M0.Runtime.Allocation.Processors.AsStr
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

structure Value (bank : RamBank) (m : Memory) (p : PAddr) (n : Nat) : Prop where
  text : Ascii.Text bank m p (n+2)
  last : ∃ x, (∀ st, ByteAt bank st m (atByte p n) x) ∧ x.toNat < 128 ∧ x ≠ 0
  zero : ∀ st, ByteAt bank st m (atByte p (n+1)) 0

def trimmed (r : RegMap) (p : PAddr) (n : Nat) (x : BitVec 8) :=
  shorter (shorter (loaded r p (n+2)) p (n+1) 0) p n x

variable {r : RegMap} {st : Bytes} {m : Memory} {p : PAddr} {off prop n : Nat}

variable {u : RegMap} {st' : Bytes}

theorem strip {bank : RamBank} {x : BitVec 8}
    (endByte : ByteAt bank st m (atByte p (n+1)) 0)
    (last : ByteAt bank st m (atByte p n) x) (ascii : x.toNat < 128) (nz : x ≠ 0)
    (small : n+2 < 2^64) (r : RegMap) :
    program.run bank checkPC (frame (loaded r p (n+2)) st m) 6 =
      some (popPC,frame (trimmed r p n x) st m) := by
  let a := loaded r p (n+2)
  let d := shorter a p (n+1) 0
  have ok : ∀ y : BitVec 8, y ≠ 0 → bcond .BNE (y.signExtend 64) 0 = true := by decide +kernel
  have l₁ := test (r := a) st m bank rfl small
  have r₁ := byte (r := a) rfl rfl endByte (by decide)
  have t₁ := trim (r := a) (p := p) (n := n+1) (x := 0) rfl m st bank false (by decide +kernel)
  have l₂ := test (r := d) (n := n) st m bank rfl (by omega)
  have r₂ := byte (r := d) rfl rfl last ascii
  have t₂ := trim (r := d) (p := p) (n := n) rfl m st bank true (ok x nz)
  exact transfer l₁ (transfer r₁ (transfer t₁ (transfer l₂ (transfer r₂ t₂))))

theorem output
    (h : Ascii.Result (call r off p (n+2)) u (saved r st off) st' off off p (n+2)) (x : BitVec 8) :
    Node.Name.Output r (restored (trimmed u p n x) (r.get 1) off) st st' (off+32) p (n+1) := by
  refine ⟨rfl,rfl,h.gp,h.tp,rfl,rfl,?_,?_⟩
  · intro d hd
    have h1 : d ≠ 1 := by intro e; subst d; revert hd; decide
    have h2 : d ≠ 2 := by intro e; subst d; revert hd; decide
    have h10 : d ≠ 10 := by intro e; subst d; revert hd; decide
    have h11 : d ≠ 11 := by intro e; subst d; revert hd; decide
    have h12 : d ≠ 12 := by intro e; subst d; revert hd; decide
    have h13 : d ≠ 13 := by intro e; subst d; revert hd; decide
    have h14 : d ≠ 14 := by intro e; subst d; revert hd; decide
    refine Eq.trans (b := u.get d) ?_ ((h.saved d hd).trans ?_)
    all_goals simp only [restored,trimmed,shorter,checked,tailRegs,loaded,call,RegMap.get,RegMap.set,
      ite_eq_right h1,ite_eq_right h2,ite_eq_right h10,ite_eq_right h11,ite_eq_right h12,
      ite_eq_right h13,ite_eq_right h14]
  intro j hj
  rw [h.kept j (by omega) (by omega),saved,write,ite_eq_right (by omega)]

theorem run (c : Context) (a : Args r st off prop p (n+2)) (val : Value c.bank m p n) :
    ∃ blocks t st', program.run c.bank KA.nodeString (frame r st m) blocks =
        some (r.get 1,frame t st' m) ∧
      Node.Name.Output r t st st' (off+32) p (n+1) := by
  have head := start c a m
  obtain ⟨_,u,st',utf,h⟩ := Ascii.run c (st := saved r st off) val.text a.call
  obtain ⟨left,link⟩ := result c a m h
  obtain ⟨x,last,ascii,nz⟩ := val.last
  have right := strip (val.zero st') (last st') ascii nz val.text.small u
  have end' := pop (u := trimmed u p n x) c a m h.sp link
  exact ⟨_,_,st',transfer head (transfer utf (transfer left (transfer right end'))),output h x⟩

end M0.Runtime.Allocation.Processors.AsStr
