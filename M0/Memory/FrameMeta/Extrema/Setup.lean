import M0.Memory.FrameMeta.Extrema.Seed

/-! The seed loads, singleton exit and compiler's unsigned division by
24 in both loop preheaders. The only finite arithmetic checks are on
the count and index, independently of memory contents. -/
namespace M0.FrameMeta.Extrema
open MachCSL LeanRV64D LeanRV64D.Functions M0.Bare M0.Mapped M0.Early M0.Regions.Normalize M0.Runtime
open M0.FrameMeta.Sites

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

variable {a : Pass} {i n : Nat} {r : RegMap} {m : Memory} {bank : RamBank}
    {xs : List Region} {x : Region}

def Seeded (a : Pass) (r : RegMap) (i n : Nat) (x : Region) : Prop :=
  r.get 8 = KA.earlyInfo ∧ r.get 11 = offset n ∧ r.get 13 = BitVec.ofNat 64 i ∧
  r.get 14 = offset i ∧ r.get 15 = KA.earlyInfo + offset i ∧ r.get 10 = x.start ∧
  match a with
  | .low => r.get 12 = offset n - 24
  | .high => r.get 18 = BitVec.ofNat 64 x.stop

private theorem jump (lt : i < n) (fits : n ≤ 512) :
    bcond .BNE (offset n - 24) (offset i) = decide (i+1 < n) := by
  cases n with
  | zero => cases lt
  | succ j =>
    have eq : offset (j+1) - 24 = offset j := by
      rw [offset,offset,Nat.mul_succ,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    rw [eq,bcond]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
    · exact (offset_distinct h (Nat.le_of_succ_le fits)).trans (decide_eq_true (Nat.succ_lt_succ h)).symm
    · simp

private theorem startAddr (pos : r.get 15 = KA.earlyInfo + offset i) :
    effective r 15 0x38 = cursor i - 16 := by
  rw [effective,pos,cursor,BitVec.add_assoc,BitVec.add_comm (offset i),← BitVec.add_assoc]
  rw [eq_comm,BitVec.sub_eq_iff_eq_add,BitVec.add_assoc _ _ (16 : PAddr),BitVec.add_comm (offset i),
    ← BitVec.add_assoc]
  rfl

theorem first (v : Seek a r i n x.start.toNat) (pos : r.get 15 = KA.earlyInfo + offset i)
    (row : Row bank m (cursor i) x) (lt : i < n) (fits : n ≤ 512) :
    ∃ q, Seeded a q i n x ∧ Early.run a.found ⟨r,m⟩ a.first bank =
      some ((if decide (i+1 < n) then a.initPC else a.finish),⟨q,m⟩) := by
  have test := jump lt fits
  cases a with
  | low =>
    let q := (r.set 10 x.start).set 12 (offset n - 24)
    refine ⟨q,⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,pos,rfl,rfl⟩,?_⟩
    unfold Pass.first firstMin
    rw [readAt .ld 10 15 0x38 _ (rv_pc% KA.frameMeta [47]) row.start (startAddr pos)]
    change Early.run (rv_pc% KA.frameMeta [48])
      ⟨(r.set 10 x.start).set 12 (applyWord (· + ·) (r.get 11) (-24)),m⟩ [firstMin[2]] bank = _
    rw [applyWord_eq,v.2.1,← BitVec.sub_eq_add_neg]
    exact branch .BNE 12 14 0x366 _ _ _ (by change bcond .BNE _ (r.get 14) = _; rw [v.2.2.2.1]; exact test)
  | high =>
    let t := (r.set 18 x.start).set 16 x.size
    refine ⟨t.set 18 (BitVec.ofNat 64 x.stop),⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,pos,?_,rfl⟩,?_⟩
    · change r.get 10 = _
      simpa using v.2.2.2.2.1
    unfold Pass.first firstMax
    rw [readAt .ld 18 15 0x38 _ (rv_pc% KA.frameMeta [67]) row.start (startAddr pos)]
    have size : effective (r.set 18 (Load.ld.extend x.start)) 15 0x40 = cursor i - 8 := by
      change r.get 15 + BitVec.signExtend 64 (0x40#12) = _
      rw [pos,cursor,BitVec.add_assoc,BitVec.add_comm (offset i),← BitVec.add_assoc,
        eq_comm,BitVec.sub_eq_iff_eq_add,BitVec.add_assoc _ _ (8 : PAddr),BitVec.add_comm (offset i),
        ← BitVec.add_assoc]
      rfl
    rw [readAt .ld 16 15 0x40 _ (rv_pc% KA.frameMeta [68]) row.size size]
    change Early.run (rv_pc% KA.frameMeta [69])
      ⟨t.set 18 (applyWord (· + ·) x.start x.size),m⟩ [firstMax[3]] bank = _
    have sum : applyWord (· + ·) x.start x.size = BitVec.ofNat 64 x.stop := by
      rw [applyWord_eq,Region.stop,BitVec.ofNat_add]; simp
    rw [sum]
    exact branch .BNE 12 14 0x382 _ _ _ (by
      change bcond .BNE (r.get 12) (r.get 14) = _
      rw [v.2.2.2.2.2.1,v.2.2.2.1]; exact test)


private def prepared (a : Pass) (r : RegMap) :=
  ((Early.run a.initPC ⟨r,[]⟩ a.setup).getD (0,⟨r,[]⟩)).2.regs

private def plus := applyWord (· + ·)
def widen (a : Pass) (j : Addr) :=
  let y := withWord j (· <<< 3)
  let z := withWord j (· <<< 4)
  match a with | .low => plus z y | .high => plus y z

private def quotient (v : Addr) :=
  mult_to_bits_half .Unsigned .Unsigned v 0xaaaaaaaaaaaaaaab .High

private def scaled (z : Addr) :=
  plus (applyWord (· &&& ·) z (-16)) (withWord (withWord z (· >>> 4)) (· <<< 3))

private def mid (a : Pass) : PAddr :=
  match a with | .low => (rv_pc% KA.frameMeta [361]) | .high => (rv_pc% KA.frameMeta [393])

private def partialRegs (a : Pass) (r : RegMap) :=
  ((Early.run a.initPC ⟨r,[]⟩ (a.setup.take 7)).getD (0,⟨r,[]⟩)).2.regs

private def dst (a : Pass) : Reg := if a = .low then 14 else 11
private def dest (a : Pass) : Reg := if a = .low then 14 else 12

private theorem prepare_run (a : Pass) (r : RegMap) (m : Memory) (b : RamBank) :
    Early.run a.initPC ⟨r,m⟩ a.setup b = some (a.entry,⟨prepared a r,m⟩) := by
  cases a <;> kernel_rfl

private theorem mul (a : Pass) (r : RegMap) :
    (partialRegs a r).get (dst a) =
      quotient (plus (applyWord (· - ·) (r.get 11) (r.get 14)) (-24)) := by
  cases a <;> kernel_rfl

private def endWord (a : Pass) (r : RegMap) :=
  let v := scaled (r.get (dst a))
  let start := plus (widen a (r.get 13)) (r.get 8)
  match a with
  | .low => plus (plus v start) 0x60
  | .high => plus (plus start v) 0x60

private theorem words (a : Pass) (r : RegMap) :
    (prepared a r).get (dest a) = endWord a (partialRegs a r) := by
  let observe := fun s : RegMap =>
    ((Early.run (mid a) ⟨s,[]⟩ (a.setup.drop 7)).getD (0,⟨s,[]⟩)).2.regs.get (dest a)
  have suffix (s : RegMap) : observe s = endWord a s := by
    unfold observe
    cases a <;> kernel_rfl
  have split : prepared a r = ((Early.run (mid a) ⟨partialRegs a r,[]⟩
      (a.setup.drop 7)).getD (0,⟨partialRegs a r,[]⟩)).2.regs := by
    clear suffix observe
    cases a <;> kernel_rfl
  exact (congrArg (fun t : RegMap => t.get (dest a)) split).trans (suffix _)

private theorem mulCheck : ∀ j : Fin 513, scaled (quotient (offset j.val)) = offset j.val := by
  decide +kernel

theorem wideCheck (a : Pass) :
    ∀ j : Fin 513, widen a (BitVec.ofNat 64 j.val) = offset j.val := by
  cases a <;> decide +kernel


private theorem ptr (i : Nat) : KA.earlyInfo + offset i + 0x60 = cursor (i+1) := by
  rw [cursor_succ,cursor,BitVec.add_assoc,BitVec.add_comm (offset i),← BitVec.add_assoc,
    BitVec.add_assoc _ (offset i),BitVec.add_comm (offset i),← BitVec.add_assoc]
  rfl

private theorem residual (k : Nat) :
    plus (applyWord (· - ·) (offset (i+1+k)) (offset i)) (-24) = offset k := by
  have split : offset (i+1+k) = offset i + 24 + offset k := by
    simp only [offset,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add]
    rfl
  rw [split,plus,applyWord_eq,applyWord_eq,BitVec.add_assoc,BitVec.add_comm (offset i),BitVec.add_sub_cancel,
    ← BitVec.sub_eq_add_neg,BitVec.add_comm (24 : Addr),BitVec.add_sub_cancel]

private theorem endPtr (v : Seeded a r i (i+1+xs.length) x)
    (fits : i+1+xs.length ≤ 512) :
    (prepared a r).get (dest a) = limit (cursor (i+1)) xs := by
  have idx : (partialRegs a r).get 13 = r.get 13 := by
    clear v
    cases a <;> kernel_rfl
  have base : (partialRegs a r).get 8 = r.get 8 := by
    clear v
    cases a <;> kernel_rfl
  have shift : widen a (BitVec.ofNat 64 i) = offset i := wideCheck a ⟨i,by omega⟩
  have size : scaled (quotient (offset xs.length)) = offset xs.length :=
    mulCheck ⟨xs.length,by omega⟩
  rw [words,endWord.eq_def]
  dsimp only
  rw [mul,v.2.1,v.2.2.2.1,residual,size,idx,v.2.2.1,shift,base,v.1]
  simp only [plus,applyWord_eq,← ptr,limit,offset]
  cases a <;> dsimp only <;> ac_rfl

theorem prepare (v : Seeded a r i (i+1+xs.length) x) (fits : i+1+xs.length ≤ 512)
    (m : Memory) (bank : RamBank) :
    ∃ q, Live a q (cursor (i+1)) (limit (cursor (i+1)) xs) x.start.toNat x.stop ∧
      Early.run a.initPC ⟨r,m⟩ a.setup bank = some (a.entry,⟨q,m⟩) := by
  refine ⟨prepared a r, ⟨?_,?_⟩,prepare_run a r m bank⟩
  · have keep : (prepared a r).get 10 = r.get 10 := by clear v; cases a <;> kernel_rfl
    rw [keep,v.2.2.2.2.2.1]; simp
  · have last := endPtr v fits
    have nextPtr : (prepared a r).get (if a = .low then 13 else 11) = cursor (i+1) := by
      have word : (prepared a r).get (if a = .low then 13 else 11) = plus (r.get 15) 0x60 := by
        clear v last
        cases a <;> kernel_rfl
      rw [word,v.2.2.2.2.1,plus,applyWord_eq,ptr]
    cases a with
    | low => exact ⟨nextPtr,last,by kernel_rfl,by kernel_rfl⟩
    | high =>
      exact ⟨nextPtr,last,by kernel_rfl,by kernel_rfl,
        Eq.trans (show (prepared .high r).get 18 = r.get 18 by kernel_rfl) v.2.2.2.2.2.2⟩

end M0.FrameMeta.Extrema
