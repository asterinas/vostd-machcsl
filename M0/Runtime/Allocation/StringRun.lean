import M0.Runtime.Allocation.StringTrim

/-! Prove the UTF-8 call, all backward NUL trimming iterations and the
indirect return. The physical field length and the length returned to
the caller are independent indices, including an empty result. -/

namespace M0.Runtime.Allocation.Processors.AsStr
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

inductive Trim (bank : RamBank) (m : Memory) (p : PAddr) : Nat → Nat → Prop where
  | empty : Trim bank m p 0 0
  | zero {n k} (prev : Trim bank m p n k)
      (data : ∀ st, ByteAt bank st m (atByte p n) 0) : Trim bank m p (n+1) k
  | last {n} {x : BitVec 8} (data : ∀ st, ByteAt bank st m (atByte p n) x)
      (ascii : x.toNat < 128) (nz : x ≠ 0) : Trim bank m p (n+1) (n+1)

structure Value (bank : RamBank) (m : Memory) (p : PAddr) (size len : Nat) : Prop where
  text : Ascii.Text bank m p size
  trim : Trim bank m p size len

variable {r u : RegMap} {st st' : Bytes} {m : Memory} {p : PAddr} {off prop size len : Nat}

structure Returned (r t : RegMap) (len : Nat) : Prop where
  length : t.get 11 = idx len
  keep : ∀ d, d ≠ 11 → d ≠ 13 → d ≠ 14 → t.get d = r.get d

theorem Trim.scan {bank : RamBank} (val : Trim bank m p size len)
    (small : size < 2^64) (ptr : r.get 10 = p) (count : r.get 14 = idx size) (st : Bytes) :
    ∃ n t, program.run bank checkPC (frame r st m) n =
      some (returnPC (len == 0),frame t st m) ∧ Returned r (prepare t (len == 0)) len := by
  have saved (r : RegMap) (p : PAddr) (n : Nat) (x : BitVec 8) (d : Reg)
      (a : d ≠ 11) (b : d ≠ 13) (c : d ≠ 14) :
      (shorter r p n x).get d = r.get d := by
    simp only [shorter,checked,tailRegs,RegMap.get,RegMap.set,
      ite_eq_right a,ite_eq_right b,ite_eq_right c]
  induction val generalizing r with
  | empty =>
    refine ⟨_,_,exhausted st m bank count,rfl,?_⟩
    intro d hd _ _
    change (r.set 11 0).get d = r.get d
    simp only [RegMap.get,RegMap.set,ite_eq_right hd]
  | @zero n k prev data ih =>
    have a := test st m bank count small
    have b := byte ptr count (data st) (by decide)
    have c := trim (n := n) (x := 0) ptr m st bank false (by decide +kernel)
    obtain ⟨_,_,rest,post⟩ := ih (r := shorter r p n 0) (by omega) ptr rfl
    refine ⟨_,_,transfer a (transfer b (transfer c rest)),post.length,?_⟩
    intro d h j k
    exact (post.keep d h j k).trans (saved _ _ _ _ d h j k)
  | @last n x data ascii nz =>
    have ok : ∀ y : BitVec 8, y ≠ 0 → bcond .BNE (y.signExtend 64) 0 = true := by decide +kernel
    have a := test st m bank count small
    have b := byte ptr count (data st) ascii
    have c := trim (n := n) ptr m st bank true (ok x nz)
    exact ⟨_,_,transfer a (transfer b c),rfl,saved _ _ _ _⟩

theorem output {t : RegMap}
    (h : Ascii.Result (call r off p size) u (saved r st off) st' off off p size)
    (ret : Returned (loaded u p size) t len) :
    Node.Name.Output r (restored t (r.get 1) off) st st' (off+32) p len := by
  refine ⟨rfl,rfl,(ret.keep 3 (by decide) (by decide) (by decide)).trans h.gp,
    (ret.keep 4 (by decide) (by decide) (by decide)).trans h.tp,
    ret.keep 10 (by decide) (by decide) (by decide),ret.length,?_,?_⟩
  · intro d hd
    have h1 : d ≠ 1 := by intro e; subst d; revert hd; decide
    have h2 : d ≠ 2 := by intro e; subst d; revert hd; decide
    have h10 : d ≠ 10 := by intro e; subst d; revert hd; decide
    have h11 : d ≠ 11 := by intro e; subst d; revert hd; decide
    have h12 : d ≠ 12 := by intro e; subst d; revert hd; decide
    have h13 : d ≠ 13 := by intro e; subst d; revert hd; decide
    have h14 : d ≠ 14 := by intro e; subst d; revert hd; decide
    refine Eq.trans (b := t.get d) ?_ ((ret.keep d h11 h13 h14).trans ?_)
    · simp only [restored,RegMap.get,RegMap.set,ite_eq_right h1,ite_eq_right h2]
    refine Eq.trans (b := u.get d) ?_ ((h.saved d hd).trans ?_)
    all_goals simp only [loaded,call,RegMap.get,RegMap.set,ite_eq_right h1,
      ite_eq_right h2,ite_eq_right h10,ite_eq_right h11,ite_eq_right h12,ite_eq_right h14]
  intro j hj
  rw [h.kept j (by omega) (by omega),saved,write,ite_eq_right (by omega)]

theorem run (c : Context) (a : Args r st off prop p size) (val : Value c.bank m p size len) :
    ∃ blocks t st', program.run c.bank KA.nodeString (frame r st m) blocks =
        some (r.get 1,frame t st' m) ∧
      Node.Name.Output r t st st' (off+32) p len := by
  have head := start c a m
  obtain ⟨_,u,st',utf,h⟩ := Ascii.run c (st := saved r st off) val.text a.call
  obtain ⟨left,link⟩ := result c a m h
  obtain ⟨_,t,scan,post⟩ := val.trim.scan (r := loaded u p size) val.text.small rfl rfl st'
  have sp := (post.keep 2 (by decide) (by decide) (by decide)).trans h.sp
  have ready : t.get 2 = loc off := by
    unfold prepare at sp
    split at sp <;> exact sp
  have end' := pop c a m (len == 0) ready link
  exact ⟨_,_,st',transfer head (transfer utf (transfer left (transfer scan end'))),output h post⟩

end M0.Runtime.Allocation.Processors.AsStr
