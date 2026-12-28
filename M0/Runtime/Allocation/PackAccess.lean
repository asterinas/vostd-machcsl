import M0.Runtime.Allocation.CountTag

/-! A verified sequence of LD or SD instructions on the local stack.
Each base register has a fixed meaning in the caller. Compressed and
full-width instructions advance by two and four bytes respectively. -/

namespace M0.Runtime.Allocation.Processors.Pack
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Op where
  base : Reg
  reg : Reg
  off : BitVec 12

def ptr := sp+0x118
def pa := KA.highPA ptr

def start (x : Reg) := if x = 2 then sp else if x = 21 then sp+0xf0 else sp+0x160
def Op.va (c : Op) := start c.base + BitVec.signExtend 64 c.off
def Op.addr (c : Op) := physical c.va
def Op.width (c : Op) : PAddr := if c.base = 2 then 2 else 4
def Op.action (c : Op) (write : Bool) : Act :=
  if write then .store .sd c.base c.reg c.off else .load .ld c.reg c.base c.off

def schedule (write : Bool) (bank : RamBank) (cont : Stack.Cont) : PAddr → List Op → Stack.Cont
  | _, [] => cont
  | pc, c :: cs => fun s => if s.1 = pc then
      (Act.run pc (pc+c.width) s.2 (c.action write) bank).bind
        (schedule write bank cont (pc+c.width) cs)
    else none

def advance (pc : PAddr) (xs : List Op) := xs.foldl (fun pc c => pc + c.width) pc

def Op.valid (c : Op) (write : Bool) :=
  (c.base = 2 ∨ c.base = 21 ∨ c.base = 22) ∧ legal c.va 8 imageBank = true ∧
    (View.Interval.mk c.addr.toNat 8).inside ⟨(KA.highPA sp).toNat,0x1c8⟩ ∧
    if write then pa.toNat ≤ c.addr.toNat ∧ c.addr.toNat + 8 ≤ pa.toNat + 0x70
    else c.addr.toNat + 8 ≤ pa.toNat ∧ 10 ≤ c.reg.toNat ∧ c.reg.toNat < 18

instance (c : Op) (w : Bool) : Decidable (c.valid w) := by
  unfold Op.valid View.Interval.inside
  split <;> infer_instance

def get (m : Memory) (a : PAddr) :=
  ((Early.access a 8 none m).map Prod.fst).getD 0

theorem value {m : Memory} {a : PAddr} (h : Has m a 8) : Word m a 8 (get m a) := by
  obtain ⟨v,hv⟩ := h
  unfold get
  unfold Word at hv
  rw [hv]
  exact hv

def updated (f : PAddr → PAddr) (r : RegMap) (xs : List Op) :=
  xs.foldl (fun r c => r.set c.reg (f c.addr)) r

variable {b : BootConfig} {m t : Memory} {r : RegMap} {i : Nat}

theorem reg (h : Live r i) (c : Op) (ok : c.base = 2 ∨ c.base = 21 ∨ c.base = 22) :
    r.get c.base = start c.base := by
  rcases ok with e | e | e <;> rw [e]
  · exact h.stack
  · exact h.fromPtr
  exact h.toPtr

theorem loads {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (work : Work m) (w : Writes m t pa 0x70)
    (cont : Stack.Cont) (pc : PAddr) (xs : List Op) (ok : ∀ c ∈ xs, c.valid false) :
    let s := updated (get m) r xs
    schedule false b.ram cont pc xs (pc,⟨r,t⟩) =
      cont (advance pc xs,⟨s,t⟩) ∧ Live s i ∧ Keeps r s := by
  induction xs generalizing pc r with
  | nil => exact ⟨rfl,h,.refl _⟩
  | cons c xs ih =>
    obtain ⟨arg,legal,area,rest⟩ := ok c List.mem_cons_self
    simp only [Bool.false_eq_true,ite_false] at rest
    have keep := Keeps.write r c.reg (get m c.addr) (Or.inr (Or.inr rest.2))
    have st : (r.set c.reg (get m c.addr)).get 2 = r.get 2 := by
      change (r.set c.reg (get m c.addr)) 2 = r 2
      exact RegMap.set_other _ _ _ _ (by intro e; rw [← e] at rest; simp at rest)
    obtain ⟨run,live,k⟩ := ih (h.keep keep st) (pc+c.width)
      (fun d hd => ok _ (List.mem_cons_of_mem _ hd))
    refine ⟨?_,live,keep.trans k⟩
    have read := w.keep (value (hasInside work area)) (Or.inr rest.1)
    have nz : c.reg ≠ 0 := by intro e; rw [e] at rest; simp at rest
    have addr := congrArg (· + BitVec.signExtend 64 c.off) (reg h c arg)
    simp only [schedule,Op.action,Bool.false_eq_true,ite_false,ite_true]
    rw [load (op := .ld) (r := r) (d := c.reg) (rs := c.base) (k := c.off)
      addr rfl (p.legal _ 8 legal) read nz,Option.bind_some]
    exact run

def Written (r : RegMap) (m : Memory) (xs : List Op) :=
  ∀ c ∈ xs, Word m c.addr 8 (r.get c.reg)

/-- The stack writes do not replace or reorder any later spans. -/
def SameRest (m t : Memory) :=
  ∀ st rest, m = (⟨initStackPA,initStackSize,st⟩ : Span) :: rest →
    ∃ u, t = (⟨initStackPA,initStackSize,u⟩ : Span) :: rest

theorem SameRest.trans {u : Memory} (h : SameRest m t) (k : SameRest t u) : SameRest m u := by
  intro st rest eq
  obtain ⟨s,e⟩ := h st rest eq
  exact k s rest e

theorem SameRest.store (t : Memory) (a v : PAddr)
    (h : (View.Interval.mk a.toNat 8).inside ⟨(KA.highPA sp).toNat,0x1c8⟩) :
    SameRest t (put a 8 v t) := by
  intro st rest eq
  subst t
  have hit : (Span.mk initStackPA initStackSize st).covers a 8 = true :=
    View.inside_iff.mp (View.Interval.trans h (by
      change (View.Interval.mk (KA.highPA sp).toNat 0x1c8).inside
        ⟨initStackPA.toNat,initStackSize⟩
      unfold View.Interval.inside
      decide +kernel))
  rw [put,ite_eq_left hit]
  exact ⟨_,rfl⟩

theorem stores {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (work : Work m) (w : Writes m t pa 0x70)
    (cont : Stack.Cont) (pc : PAddr) (xs : List Op) (ok : ∀ c ∈ xs, c.valid true)
    (sep : xs.Pairwise fun c d => apart d.addr 8 c.addr 8) :
    ∃ u, schedule true b.ram cont pc xs (pc,⟨r,t⟩) =
      cont (advance pc xs,⟨r,u⟩) ∧ Writes m u pa 0x70 ∧ Written r u xs ∧
      (∀ a v, Word t a 8 v → (∀ c ∈ xs, apart c.addr 8 a 8) → Word u a 8 v) ∧ SameRest t u := by
  induction xs generalizing pc t with
  | nil => exact ⟨t,rfl,w,by simp [Written],(fun _ _ h _ => h),fun st _ e => ⟨st,e⟩⟩
  | cons c xs ih =>
    obtain ⟨arg,legal,area,rest⟩ := ok c List.mem_cons_self
    simp only [ite_true] at rest
    have one := Writes.store t c.addr 8 (r.get c.reg)
    have inc := w.trans (one.widen rest.1 rest.2)
    obtain ⟨u,run,writes,stored,keep,tail⟩ := ih inc (pc+c.width)
      (fun d hd => ok _ (List.mem_cons_of_mem _ hd)) (List.pairwise_cons.mp sep).2
    have cell := w.has (hasInside work area)
    refine ⟨u,?_,writes,?_,?_,(SameRest.store t _ _ area).trans tail⟩
    · have addr := congrArg (· + BitVec.signExtend 64 c.off) (reg h c arg)
      simp only [schedule,Op.action,ite_true]
      rw [store (op := .sd) (r := r) (rs := c.base) (rt := c.reg) (k := c.off)
        addr rfl (p.legal _ 8 legal) cell,Option.bind_some]
      exact run
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact keep _ _ (same cell _) (List.pairwise_cons.mp sep).1
      exact stored _ hd
    intro q v hv away
    exact keep _ _ (one.keep hv (away _ List.mem_cons_self))
      (fun d hd => away d (List.mem_cons_of_mem _ hd))

end M0.Runtime.Allocation.Processors.Pack
