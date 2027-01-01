import M0.Certificates.Family.Queries.FindNext.Ordinary.Memory

/-! A batch of word-aligned stack writes. Widths of one and two bytes
are retained exactly for the delimiter and split iterator flags. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot assign)
open SkipEnter (load move)
open SkipReturn.Search (slot value)
open Pattern (Arg Params)
set_option maxHeartbeats 5800000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j limit len n m k size : Nat} {s t u : Model} {r : Regs} {xs ys zs : Cells}
  {p a : PAddr} {v : Value} {name : Fdt.Name}

structure Field where
  word : Nat
  bytes : Nat
  arg : Value

def Field.place (p : PAddr) (f : Field) : Cell :=
  ⟨offset (p + addr (f.word*8)),f.bytes,f.arg⟩

def plant (p : PAddr) (fs : List Field) (xs : Cells) :=
  fs.foldr (fun f ys => (f.place p).put ys) xs

def Ordered (lo hi : Nat) (fs : List Field) : Prop :=
  (∀ f ∈ fs, lo ≤ f.word ∧ f.word < hi ∧ f.bytes ≤ 8) ∧
    fs.Pairwise (fun x y => x.word ≠ y.word)

def Survives (xs ys : Cells) (lo hi : Nat) :=
  ∀ c ∈ xs, c.pos+c.width ≤ lo ∨ hi ≤ c.pos → c ∈ ys

structure Frame (p : PAddr) (fs : List Field) (xs : Cells) : Prop where
  separate : Separate xs
  owns : ∀ f ∈ fs, f.place p ∈ xs

section

variable {fs : List Field} {lo hi count : Nat}

theorem batch (layout : ∀ i : Fin count, offset (p + addr (i.val*8)) = offset p + i.val*8)
    (bound : hi ≤ count) (ok : Ordered lo hi fs) (sep : Separate xs) :
    Frame p fs (plant p fs xs) ∧
      Survives xs (plant p fs xs) (offset p + lo*8) (offset p + hi*8) := by
  have index (f : Field) (lt : f.word < hi) :
      (f.place p).pos = offset p + f.word*8 :=
    layout ⟨f.word,by omega⟩
  induction fs with
  | nil => exact ⟨⟨sep,by simp⟩,fun _ mem _ => mem⟩
  | cons f fs ih =>
    have first := ok.1 f List.mem_cons_self
    have later := List.pairwise_cons.mp ok.2
    have rest := fun x hx => ok.1 x (List.mem_cons_of_mem f hx)
    obtain ⟨frame,keep⟩ := ih ⟨rest,later.2⟩
    have pos := index f first.2.1
    change Frame p (f::fs) ((f.place p).put (plant p fs xs)) ∧
      Survives xs ((f.place p).put (plant p fs xs)) _ _
    refine ⟨⟨frame.separate.put _,?_⟩,?_⟩
    · intro x mem
      rcases List.mem_cons.mp mem with rfl|laterMem
      · exact List.mem_cons_self
      have limit := rest x laterMem
      have distinct := later.1 x laterMem
      refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨frame.owns x laterMem,?_⟩)
      rw [Cell.disjoint,pos,index x limit.2.1,Bool.or_eq_true]
      rcases Nat.lt_or_gt_of_ne distinct with lt|gt
      · left
        apply decide_eq_true
        change offset p + f.word*8 + f.bytes ≤ offset p + x.word*8
        omega
      right
      apply decide_eq_true
      change offset p + x.word*8 + x.bytes ≤ offset p + f.word*8
      omega
    intro c mem outside
    refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨keep c mem outside,?_⟩)
    rw [Cell.disjoint,pos,Bool.or_eq_true]
    rcases outside with right|left
    · right
      apply decide_eq_true
      omega
    left
    apply decide_eq_true
    change offset p + f.word*8 + f.bytes ≤ c.pos
    omega

theorem Frame.keep (saved : Frame p fs xs) (sep : Separate ys) (safe : Survives xs ys lo hi)
    (clear : ∀ f ∈ fs, (f.place p).pos+(f.place p).width ≤ lo ∨ hi ≤ (f.place p).pos) :
    Frame p fs ys :=
  ⟨sep,fun f hf => safe _ (saved.owns f hf) (clear f hf)⟩

omit [Stack.Window] in
theorem Survives.put (xs : Cells) (c : Cell) : Survives xs (c.put xs) c.pos (c.pos+c.width) := by
  intro f mem h
  apply List.mem_cons_of_mem
  exact List.mem_filter.mpr ⟨mem,by simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq];exact h.symm⟩

end

theorem Frame.read {fs : List Field} {k : Nat} (h : Frame p fs xs)
    (ok : Writable d (p + addr (k*8)) 8) (owned : Field.mk k 8 v ∈ fs) :
    Slot xs (p + addr (k*8)) v := by
  have mem := h.owns ⟨k,8,v⟩ owned
  change Cell.mk (offset (p + addr (k*8))) 8 v ∈ xs at mem
  exact ⟨ok.1,ok.2.1,h.separate.lookupOf (by decide : 0 < 8) mem⟩

theorem Frame.byte {fs : List Field} {k bytes : Nat} {word : PAddr}
    (h : Frame p fs xs) (ok : Writable d a 1) (owned : Field.mk k bytes (.lit word) ∈ fs)
    (idx : offset a = offset (p + addr (k*8))+n) (bound : n < bytes) :
    fetch d xs .lbu (.lit a) = some (.lit ((nthByte (trunc bytes word) n).setWidth 64)) := by
  let c := Field.mk k bytes (.lit word)
  have sub : [c.place p] ⊆ xs := by
    intro x mem
    rw [List.mem_singleton.mp mem]
    exact h.owns _ owned
  let v := (nthByte (trunc bytes word) n).setWidth 64
  have hit : peek (offset a) 1 [c.place p] = some (.lit v) := by
    unfold peek
    rw [ite_eq_left rfl,narrow,ite_eq_left]
    · simp only [c,Field.place,idx,Nat.add_sub_cancel_left]
      rfl
    simp only [c,Field.place,idx]
    omega
  rw [fetch,ite_eq_left (show legal a Load.lbu.width Stack.localBank = true from ok.1),
    ite_eq_left (show inStack a Load.lbu.width = true from ok.2.1)]
  change (peek (offset a) 1 xs).bind (extend .lbu) = _
  rw [h.separate.peekOf sub (by decide) hit]
  have restore (x : BitVec 8) : BitVec.extractLsb' 0 8 (BitVec.setWidth 64 x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,hk,Nat.zero_add,decide_true,
      Bool.true_and,show k < 64 by omega]
  change some (Value.lit ((v.extractLsb' 0 8).setWidth 64)) = _
  unfold v
  rw [restore]

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
