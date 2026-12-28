import M0.Runtime.LowerHex.Code
import M0.Runtime.Allocation.Instructions

/-! One iteration reads exactly one nibble and writes one byte.
The loop head is shared by the taken and fall-through proofs. -/
namespace M0.Runtime.LowerHex
open MachCSL M0.Bare M0.Early M0.Mapped
open M0.Early.Instruction (execute)
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

def Preserved (r q : RegMap) := ∀ j : BitVec 5, (j < 10 ∨ 15 < j) → q.get j = r.get j

structure Live (l : Layout) (b : Buffer) (r : RegMap) (x : PAddr) (k : Nat) : Prop where
  value : r.get 10 = x
  cursor : r.get 11 = b.cursor k
  table : r.get 12 = l.table
  count : r.get 15 = BitVec.ofNat 64 k

variable {l : Layout} {b : Buffer} {c : Code} {bank : RamBank} {m : Memory}
    {r : RegMap} {x : PAddr} {k : Nat}

theorem prepare (link : Linked l c) (v : Input b r x) (st : Bytes) :
    ∃ q, Early.run l.entry ⟨r,b.mem st m⟩ c.setup bank =
      some (l.entry+12,⟨q,b.mem st m⟩) ∧ Live l b q x 0 ∧ Preserved r q := by
  let q := ((r.set 12 (c.lut.upper l.entry)).set 11 (b.sp+23)).set 12 l.table
  refine ⟨q,Instruction.link link.setup ?_,⟨v.value,?_,rfl,v.count⟩,?_⟩
  · simp (disch := decide) only [ite_eq_left,enter,execute,↓reduceIte,Act.run,Action.compute,computeSimple,
      Option.map_some,Option.bind_some]
    change some (l.entry+12,Early.State.mk
      (((r.set 12 (c.lut.upper l.entry)).set 11 (applyWord (· + ·) (r.get 2) 23)).set 12
       (applyWord (· + ·) (c.lut.upper l.entry) (BitVec.signExtend 64 c.lut.lo))) (b.mem st m)) = _
    rw [applyWord_eq,applyWord_eq,v.stack,← Ref.addr,link.table]
  · change b.sp + 23 = b.sp + 23 - 0
    simp
  · intro j hj
    simp [q,RegMap.get,RegMap.set,show j ≠ 11#5 by rintro rfl; exact absurd hj (by decide),show j ≠ 12#5 by rintro rfl; exact absurd hj (by decide)]

theorem nibble (x : PAddr) : x &&& 15 = BitVec.ofNat 64 (x.toNat % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

def shifted (r : RegMap) (x table : PAddr) :=
  ((r.set 13 (x &&& 15)).set 10 (x >>> 4)).set 13 (table + BitVec.ofNat 64 (x.toNat % 16))

def advanced (l : Layout) (b : Buffer) (r : RegMap) (x : PAddr) (k : Nat) :=
  let q := (shifted r x l.table).set 13 (BitVec.setWidth 64 (ascii (x.toNat % 16)))
  (q.set 15 (BitVec.ofNat 64 (k+1))).set 11 (b.cursor (k+1))

theorem nextLive (v : Live l b r x k) :
    Live l b (advanced l b r x k) (x >>> 4) (k+1) ∧ Preserved r (advanced l b r x k) := by
  refine ⟨⟨rfl,rfl,v.table,rfl⟩,?_⟩
  intro j hj
  simp [advanced,shifted,RegMap.get,RegMap.set,show j ≠ 10#5 by rintro rfl; exact absurd hj (by decide),show j ≠ 11#5 by rintro rfl; exact absurd hj (by decide),
    show j ≠ 13#5 by rintro rfl; exact absurd hj (by decide),show j ≠ 15#5 by rintro rfl; exact absurd hj (by decide)]

private theorem storeByte (h : Valid l b bank m) (hk : k < 16) (st : Bytes)
    (cur : r.get 11 = b.cursor k) (d : Byte) (val : r.get 13 = BitVec.setWidth 64 d)
    (pc npc : PAddr) :
    Act.run pc npc ⟨r,b.mem st m⟩ (.store .sb 11 13 0) bank =
      some (npc,⟨r,b.mem (write st (b.top-1-k) 1 d) m⟩) := by
  obtain ⟨ok,pos⟩ := h.stack ⟨k,hk⟩
  change (physical (b.cursor k)).toNat = b.base.toNat + (b.top-1-k) at pos
  have hit : (Span.mk b.base b.size st).covers (physical (b.cursor k)) 1 = true := by
    have := h.room
    have := h.fits
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq,pos]
    omega
  have off : (Span.mk b.base b.size st).offset (physical (b.cursor k)) = b.top-1-k := by
    simp [Span.offset,pos]
  rw [Allocation.store (op := .sb) (r := r) (m := b.mem st m) (rs := 11) (rt := 13) (k := 0) (va := b.cursor k) (by rw [cur]; exact BitVec.add_zero _)
    rfl ok ⟨_,(Allocation.head_word hit).mpr rfl⟩]
  have eq : Store.value .sb (r.get 13) = d := by
    rw [val]; simp [Store.value]
    rw [BitVec.extractLsb'_setWidth_of_le (by decide)]
    simp
    rfl
  simp only [eq,Buffer.mem,Allocation.put,Store.width,hit,↓reduceIte,Span.set,off]

theorem iteration (link : Linked l c) (h : Valid l b bank m) (v : Live l b r x k)
    (hk : k < 16) (st : Bytes) :
    Early.run (l.entry+12) ⟨r,b.mem st m⟩ c.loop bank =
      some ((if x >>> 4 = 0 then l.entry+34 else l.entry+12),
        ⟨advanced l b r x k,b.mem (write st (b.top-1-k) 1 (ascii (x.toNat % 16))) m⟩) := by
  apply Instruction.link link.loop
  let p := l.entry
  let z := applyWord (· &&& ·) (r.get 10) 15
  let u := withWord (r.get 10) fun a => a >>> 4
  have arith : ((r.set 13 z).set 10 u).set 13 (applyWord (· + ·) z (r.get 12)) =
      shifted r x l.table := by
    simp only [z,u,applyWord_eq,withWord_eq,v.value,v.table,shifted,nibble,BitVec.add_comm]
  have first (ys : List Instruction) :
      execute bank (p+12) ⟨r,b.mem st m⟩ ((body p).take 3 ++ ys) =
        execute bank (p+20) ⟨shifted r x l.table,b.mem st m⟩ ys := by
    simp (disch := decide) only [body,List.take_succ_cons,List.take_zero,List.cons_append,
      List.nil_append,ite_eq_left,execute,↓reduceIte,Act.run,Action.compute,computeSimple,checkedWrite,
      Option.map_some,Option.bind_some]
    rw [← arith]
    rfl
  rw [← List.take_append_drop 3 (body l.entry),first]
  let i : Fin 16 := ⟨x.toNat % 16,by omega⟩
  let d := ascii i.val
  let q := (shifted r x l.table).set 13 (BitVec.setWidth 64 d)
  have readByte := Allocation.load (r := shifted r x l.table) (op := .lbu) (rs := 13) (k := 0)
    (pc := p+20) (npc := p+24) (d := 13) (va := l.table + BitVec.ofNat 64 i.val)
    (by exact BitVec.add_zero _) rfl (h.lut i).1 ((h.lut i).2 st) (by decide)
  have putByte := storeByte h hk st (r := q) v.cursor d rfl (p+24) (p+28)
  unfold body
  simp only [List.drop_succ_cons,List.drop_zero]
  rw [execute,ite_eq_left rfl,readByte,Option.bind_some]
  change execute bank (p+24) ⟨q,b.mem st m⟩ _ = _
  rw [execute,ite_eq_left rfl,putByte,Option.bind_some]
  let mem := b.mem (write st (b.top-1-k) 1 d) m
  have update : (q.set 15 (applyWord (· + ·) (q.get 15) 1)).set 11
      (applyWord (· + ·) (q.get 11) (-1)) = advanced l b r x k := by
    have a : q.get 15 = BitVec.ofNat 64 k := v.count
    have w : q.get 11 = b.cursor k := v.cursor
    rw [applyWord_eq,applyWord_eq,a,w]
    have step : b.cursor k + -1 = b.cursor (k+1) := by
      change b.sp + 23 - BitVec.ofNat 64 k + -1 = b.sp + 23 - BitVec.ofNat 64 (k+1)
      rw [BitVec.ofNat_add,← BitVec.sub_sub,BitVec.sub_eq_add_neg (b.sp + 23 - BitVec.ofNat 64 k)]; rfl
    rw [step,show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k+1) by rw [BitVec.ofNat_add];rfl]
    rfl
  have advance (ys : List Instruction) :
      execute bank (p+28) ⟨q,mem⟩ (((body p).drop 5).take 2 ++ ys) =
        execute bank (p+32) ⟨advanced l b r x k,mem⟩ ys := by
    simp (disch := decide) only [body,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
      List.take_zero,List.cons_append,List.nil_append,ite_eq_left,execute,↓reduceIte,Act.run,
      Action.compute,computeSimple,Option.map_some,Option.bind_some]
    rw [← update]; rfl
  change execute bank (p+28) ⟨q,mem⟩ ((body p).drop 5) = _
  rw [← List.take_append_drop 2 ((body p).drop 5),advance]
  change execute bank (p+32) ⟨advanced l b r x k,mem⟩
    [⟨p+32,p+34,.core (.simple (.branch .BNE 10 0 0x1fec))⟩] = _
  have dest : p+32 + BitVec.signExtend 64 (0x1fec : BitVec 13) = p+12 := by
    rw [BitVec.add_assoc]; rfl
  have test : (advanced l b r x k).get 10 = x >>> 4 := rfl
  rw [execute,ite_eq_left rfl,Act.run,Action.compute,computeSimple]
  dsimp only
  rw [dest,ite_eq_left ⟨by decide,link.even⟩,withWord_eq,withWord_eq,test]
  change some ((if (x >>> 4 != 0) then p+12 else p+34),Early.State.mk (advanced l b r x k) mem) = _
  by_cases he : x >>> 4 = 0
  · rw [ite_eq_right (by simp [he]),ite_eq_left he]
  · rw [ite_eq_left (bne_iff_ne.mpr he),ite_eq_right he]

end M0.Runtime.LowerHex
