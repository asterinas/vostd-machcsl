import M0.Certificates.Family.Queries.Segments.Link

/-! Characterize when the linked nodeFind rule takes a whole FDT_NOP
run from file bytes. The slice may start anywhere in the tree. The
file need not share a fixed structure or a fixed number of nodes. -/
namespace M0.Runtime.Reloc.Family.Queries.Nop
open MachCSL M0.Early M0.Bare M0.Mapped ByteScan
open private M0.Runtime.Reloc.Family.Queries.Nop.scan from M0.Certificates.Family.Queries.Nop

set_option maxHeartbeats 1000000
set_option maxRecDepth 32768

variable [Stack.Window] {dt : File} {mask : Mask} {d : Data} {s : Model}
    {start len count i : Nat}

/-- A big-endian FDT_NOP whose four bytes are outside all guarded fields. -/
def Allowed (dt : File) (mask : Mask) (j : Nat) : Prop :=
  Fdt.word dt j = 4 ∧ ∀ i : Fin 4, mask.outside (j + i.val) 1

instance (dt : File) (mask : Mask) (j : Nat) : Decidable (Allowed dt mask j) := by
  unfold Allowed
  infer_instance

private theorem read_iff {j : Nat} {a : PAddr} (kind : Decode) (x : BitVec 8) (s : Model)
    (text : d.text = Dtb.byte dt) (size : d.size = dt.size) (small : dt.size < 2^64)
    (addr : a.toNat = j) (inside : j < dt.size) :
    byte mask d s.cells kind.op a (.lit (kind.word x)) ↔
      mask.outside j 1 ∧ dt.byte j = x.toNat := by
  have width : kind.op.width = 1 := by cases kind <;> rfl
  have load (free : mask.outside j 1) :
      fetch d s.cells kind.op (.ptr a) = some (.lit (kind.word (Dtb.byte dt j))) := by
    have got := (Storage.read (h := mask) (d := d) .tree kind s j (decide_eq_true free)
      (by change j < d.size; omega) (by omega)).2
    change fetch d s.cells kind.op (.ptr (BitVec.ofNat 64 j + 0)) =
      some (.lit (kind.word (d.text j))) at got
    rw [text,show BitVec.ofNat 64 j + (0 : PAddr) = BitVec.ofNat 64 j from BitVec.add_zero _,←addr,BitVec.ofNat_toNat,BitVec.setWidth_eq] at got
    rwa [addr] at got
  have take (v : BitVec 8) : (kind.word v).setWidth 8 = v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    cases kind <;> simp [Decode.word,BitVec.getElem_signExtend,lt,
      show i < 64 by omega]
  unfold byte
  rw [width,addr,←byteNat]
  constructor
  · rintro ⟨free,eq⟩
    rw [load free] at eq
    have same := congrArg (BitVec.setWidth 8) (Value.lit.inj (Option.some.inj eq))
    rw [take,take] at same
    exact ⟨free,congrArg BitVec.toNat same⟩
  rintro ⟨free,eq⟩
  exact ⟨free,by rw [load free,BitVec.eq_of_toNat_eq eq]⟩

private theorem token_iff {a : PAddr} {j : Nat} (s : Model)
    (text : d.text = Dtb.byte dt) (size : d.size = dt.size) (small : dt.size < 2^64)
    (addr : a.toNat = j) (inside : j+4 ≤ dt.size) :
    token mask d s.cells a ↔ Allowed dt mask j := by
  have forByte (kind : Decode) (x : BitVec 8) (k : Nat) (lt : k < 4) :=
    read_iff (mask := mask) (a := a + BitVec.ofNat 64 k) (j := j+k)
      kind x s text size small (by
        rw [BitVec.toNat_add,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]) (by omega)
  change byte mask d s.cells Decode.unsigned.op (a+BitVec.ofNat 64 1) (.lit (Decode.unsigned.word 0)) ∧
    byte mask d s.cells Decode.unsigned.op (a+BitVec.ofNat 64 2) (.lit (Decode.unsigned.word 0)) ∧
    byte mask d s.cells Decode.signed.op (a+BitVec.ofNat 64 3) (.lit (Decode.signed.word 4)) ∧
    byte mask d s.cells Decode.unsigned.op (a+BitVec.ofNat 64 0) (.lit (Decode.unsigned.word 0)) ↔ _
  rw [forByte .unsigned 0 1 (by decide),forByte .unsigned 0 2 (by decide),
    forByte .signed 4 3 (by decide),forByte .unsigned 0 0 (by decide)]
  simp only [Allowed,Fdt.word,Fdt.be,Nat.add_zero,show (0 : BitVec 8).toNat = 0 by rfl,
    show (4 : BitVec 8).toNat = 4 by rfl]
  constructor
  · rintro ⟨⟨f1,e1⟩,⟨f2,e2⟩,⟨f3,e3⟩,f0,e0⟩
    refine ⟨by omega,?_⟩
    intro k
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl
    · exact f0
    · exact f1
    · exact f2
    exact f3
  rintro ⟨word,free⟩
  exact ⟨⟨free 1,by omega⟩,⟨free 2,by omega⟩,⟨free 3,by omega⟩,free 0,by omega⟩

private theorem scan_eq {p : PAddr} {fuel : Nat} {cs : Cells}
    (lo : i ≤ count) (hi : count ≤ i+fuel)
    (yes : ∀ k, i ≤ k → k < count → token mask d cs (pos p k))
    (stop : count = i+fuel ∨ ¬token mask d cs (pos p count)) :
    M0.Runtime.Reloc.Family.Queries.Nop.scan mask d cs p i fuel = count := by
  induction fuel generalizing i with
  | zero =>
    rw [M0.Runtime.Reloc.Family.Queries.Nop.scan]
    omega
  | succ fuel ih =>
    rw [M0.Runtime.Reloc.Family.Queries.Nop.scan]
    by_cases eq : i = count
    · subst i
      rw [ite_eq_right (stop.resolve_left (by omega))]
    rw [ite_eq_left (yes i (Nat.le_refl _) (by omega))]
    exact ih (by omega) (by omega) (fun k a b => yes k (by omega) b) (by
      rw [show i+1+fuel = i+(fuel+1) by omega]
      exact stop)

/-- The last complete token remains available to the caller. The loop's
signed length branch takes precedence, even if that token is a NOP. -/
structure Run (dt : File) (mask : Mask) (start len count : Nat) : Prop where
  small : dt.size < 2^64
  inside : start+len ≤ dt.size
  signed : len < 2^63
  room : 4*count + 4 ≤ len
  words : ∀ i : Fin count, Allowed dt mask (start + 4 * i.val)
  stop : len < 4*count + 8 ∨ ¬ Allowed dt mask (start + 4*count)

omit [Stack.Window] in
theorem Run.unique (h : Run dt mask start len count) (k : Run dt mask start len i) :
    count = i := by
  have le {n m : Nat} (a : Run dt mask start len n) (b : Run dt mask start len m) : m ≤ n := by
    apply Nat.le_of_not_gt
    intro lt
    have := b.room
    exact (a.stop.resolve_left (by omega)) (b.words ⟨n,lt⟩)
  exact Nat.le_antisymm (le k h) (le h k)

omit [Stack.Window] in
/-- Every in-bounds slice with at least one complete word has a maximal
readable prefix, even for arbitrary file contents and field masks. -/
theorem Run.ofSlice (mask : Mask) (small : dt.size < 2^64) (inside : start+len ≤ dt.size)
    (signed : len < 2^63) (room : 4 ≤ len) : ∃ n, Run dt mask start len n := by
  suffices extend : ∀ (fuel n : Nat), len < 4*(n+fuel)+8 → 4*n+4 ≤ len →
      (∀ i : Fin n, Allowed dt mask (start + 4 * i.val)) → ∃ k, Run dt mask start len k by
    exact extend (len / 4) 0 (by omega) room (fun i => Fin.elim0 i)
  intro fuel
  induction fuel with
  | zero =>
    intro n last fits words
    exact ⟨n,small,inside,signed,fits,words,.inl last⟩
  | succ fuel ih =>
    intro n last fits words
    by_cases stop : len < 4*n+8 ∨ ¬ Allowed dt mask (start+4*n)
    · exact ⟨n,small,inside,signed,fits,words,stop⟩
    have space : ¬ len < 4*n+8 := fun short => stop (.inl short)
    refine ih (n+1) (by omega) (by omega) ?_
    intro j
    by_cases lt : j.val < n
    · exact words ⟨j.val,lt⟩
    rw [show j.val = n by omega]
    exact Decidable.of_not_not fun blocked => stop (.inr blocked)

/-- Entry can follow any previous search that left these four live values. -/
structure Ready (s : Model) (start len : Nat) : Prop where
  length : s.regs.get 10 = .lit (BitVec.ofNat 64 len)
  ptr : s.regs.get 11 = .ptr (BitVec.ofNat 64 start)
  tag : s.regs.get 12 = .lit mark
  test : s.regs.get 13 = .lit 7

def finish (s : Model) (start len count : Nat) : Cut :=
  Cut.freeze restart (cursor (after s.regs count) s.cells
    (BitVec.ofNat 64 (start+4*count)) (BitVec.ofNat 64 (len-4*count)))

private theorem Run.detect (h : Run dt mask start len count) (s : Model)
    (text : d.text = Dtb.byte dt) (size : d.size = dt.size) :
    M0.Runtime.Reloc.Family.Queries.Nop.scan mask d s.cells (BitVec.ofNat 64 start) 0
      (min (d.size / 4) ((len - 4) / 4)) = count := by
  have inside := h.inside
  have small := h.small
  have room := h.room
  have ok (i : Nat) (hi : i ≤ count) :
      token mask d s.cells (pos (BitVec.ofNat 64 start) i) ↔ Allowed dt mask (start+4 * i) := by
    apply token_iff s text size small _ (by omega)
    rw [pos,←BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine scan_eq (by omega) (by omega) (fun i _ hi => (ok i (by omega)).mpr (h.words ⟨i,hi⟩)) ?_
  rcases h.stop with few | blocked
  · exact .inl (by omega)
  exact .inr (fun t => blocked ((ok _ (Nat.le_refl _)).mp t))

/-- Completeness of proposal generation for a maximal readable NOP run.
The zero-length case declines the shortcut and leaves the ordinary
interpreter in charge of the next branch. -/
theorem Run.propose (h : Run dt mask start len count) (ready : Ready s start len)
    (text : d.text = Dtb.byte dt) (size : d.size = dt.size) :
    (rule mask d).apply restart s =
      if count = 0 then none else some (2*count,finish s start len count) := by
  have signed := h.signed
  have room := h.room
  have exactLen : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have passed : s.regs.get 12 = .lit mark ∧ s.regs.get 13 = .lit 7 ∧ len < 2^63 :=
    ⟨ready.tag,ready.test,signed⟩
  change segment mask d restart s = _
  simp only [segment,ready.length,ready.ptr,exactLen,ite_eq_left passed,
    h.detect s text size]
  have remaining : left (BitVec.ofNat 64 len) count = BitVec.ofNat 64 (len-4*count) := by
    apply BitVec.eq_of_toNat_eq
    have k : (BitVec.ofNat 64 (4*count)).toNat = 4*count := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rw [left,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,k,exactLen]; omega),k,exactLen,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [pos,←BitVec.ofNat_add,remaining]
  rfl

omit [Stack.Window] in
/-- A parser may have consumed a prefix before reaching the restart site.
The remaining run ends at exactly the same byte. -/
theorem Run.drop (h : Run dt mask start len count) (i : Nat) (le : i ≤ count) :
    Run dt mask (start + 4 * i) (len - 4 * i) (count - i) := by
  have inside := h.inside
  have signed := h.signed
  have room := h.room
  refine ⟨h.small,by omega,by omega,by omega,?_,?_⟩
  · intro j
    rw [show start + 4 * i + 4 * j.val = start + 4 * (i + j.val) by omega]
    exact h.words ⟨i+j.val,by omega⟩
  rw [show start + 4 * i + 4 * (count - i) = start + 4 * count by omega]
  exact h.stop.imp (by omega) id

/-- The default segment rule returns exactly two checked blocks per
token. All caller state outside the cursor and scratch registers is
preserved. The next call at the final cut declines the shortcut. -/
theorem Run.checked (h : Run dt mask start len count) (ready : Ready s start len)
    (text : d.text = Dtb.byte dt) (size : d.size = dt.size) (positive : count ≠ 0) :
    let names := Segments.names dt d text size mask
    let q := finish s start len count
    names.apply restart s = some (2*count,q) ∧
      Family.advance mask d (Cut.freeze restart s) (2*count) = some q ∧
      names.apply q.pc q.model = none := by
  have hit := h.propose ready text size
  rw [ite_eq_right positive] at hit
  refine ⟨hit,(rule mask d).sound hit,?_⟩
  have again : Ready (finish s start len count).model (start+4*count) (len-4*count) := by
    rw [finish,Cut.thaw]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have done := h.drop count (Nat.le_refl _)
  rw [Nat.sub_self] at done
  exact done.propose again text size

/-- The caller supplies no token count or predicate on the slice bytes.
The ordinary rule either declines at entry or checks the unique maximal
run and declines at the resulting cursor. -/
theorem checkedSlice (mask : Mask) (ready : Ready s start len)
    (text : d.text = Dtb.byte dt) (size : d.size = dt.size)
    (small : dt.size < 2^64) (inside : start+len ≤ dt.size)
    (signed : len < 2^63) (room : 4 ≤ len) :
    let names := Segments.names dt d text size mask
    ∃ n, Run dt mask start len n ∧
      if n = 0 then names.apply restart s = none else
        let q := finish s start len n
        names.apply restart s = some (2*n,q) ∧
        Family.advance mask d (Cut.freeze restart s) (2*n) = some q ∧
        names.apply q.pc q.model = none := by
  obtain ⟨n,h⟩ := Run.ofSlice mask small inside signed room
  refine ⟨n,h,?_⟩
  split
  · rename_i zero
    subst n
    exact h.propose ready text size
  · rename_i pos
    exact h.checked ready text size pos

end M0.Runtime.Reloc.Family.Queries.Nop
