import M0.Code.Advance
import M0.Runtime.Allocation.Logger

/-! The mixed-width stores and loads in count_processors' 0x230-byte
stack frame. The saved register area straddles the two physical spans
already present at the entry of ostdInit. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report M0.Rust.PostFdt

set_option maxHeartbeats 2800000
set_option maxRecDepth 16384

def sp := KernelInit.linked.second - 0x230
def base := KA.highPA (sp+0x1c8)
def link := rv_next% Logger.retPC [2]
def finish := rv_pc% KA.processorCount [168]

abbrev Pair := Reg × BitVec 12

def saved : List Pair := [(1,0x228),(8,0x220),(9,0x218),(18,0x210),(19,0x208),(20,0x200),
  (21,0x1f8),(22,0x1f0),(23,0x1e8),(24,0x1e0),(25,0x1d8),(26,0x1d0),(27,0x1c8)]

def width (c : Pair) : PAddr := if c.2.toNat < 512 then 2 else 4
def address (c : Pair) := physical (sp + BitVec.signExtend 64 c.2)

def valid (c : Pair) :=
  legal (sp + BitVec.signExtend 64 c.2) 8 imageBank = true ∧
  base.toNat ≤ (address c).toNat ∧ (address c).toNat + 8 ≤ base.toNat + 104 ∧
  c.1 ≠ 0 ∧ c.1 ≠ 2 ∧
  ((View.Interval.mk (address c).toNat 8).inside ⟨(KA.stackTop-0x280).toNat,0x1a8⟩ ∨
    (View.Interval.mk (address c).toNat 8).inside ⟨savePA.toNat,0x28⟩)

instance (c : Pair) : Decidable (valid c) := by unfold valid View.Interval.inside; infer_instance

theorem validSaved : ∀ c ∈ saved, valid c := by
  simp only [saved,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

def Slots (m : Memory) (xs : List Pair) := ∀ c ∈ xs, Has m (address c) 8
def Restores (r : RegMap) (m : Memory) (xs : List Pair := saved) :=
  ∀ c ∈ xs, Word m (address c) 8 (r.get c.1)

def stores (bank : RamBank) (cont : Stack.Cont) : PAddr → List Pair → Stack.Cont
  | _, [] => cont
  | pc, c :: cs => fun s => if s.1 = pc then
      (Act.run pc (pc+width c) s.2 (.store .sd 2 c.1 c.2) bank).bind
        (stores bank cont (pc+width c) cs)
    else none

def loads (bank : RamBank) (cont : Stack.Cont) : PAddr → List Pair → Stack.Cont
  | _, [] => cont
  | pc, c :: cs => fun s => if s.1 = pc then
      (Act.run pc (pc+width c) s.2 (.load .ld c.1 2 c.2) bank).bind
        (loads bank cont (pc+width c) cs)
    else none

def advance (pc : PAddr) (xs : List Pair) := xs.foldl (fun pc c => pc + width c) pc

variable {b : BootConfig} {m : Memory} {r old : RegMap}

theorem slots (mem : Space b m) : Slots m saved := by
  intro c hc
  rcases (validSaved c hc).2.2.2.2.2 with h|h
  · exact hasInside mem.low h
  exact hasInside mem.high h

theorem push {allowHigh : Bool} (p : Plan b allowHigh) (hs : r.get 2 = sp) (cont : Stack.Cont) (pc : PAddr)
    (xs : List Pair) (cells : Slots m xs) (ok : ∀ c ∈ xs, valid c)
    (sep : xs.Pairwise fun c d => apart (address d) 8 (address c) 8) :
    ∃ t, stores b.ram cont pc xs (pc,⟨r,m⟩) =
      cont (advance pc xs,⟨r,t⟩) ∧ Writes m t base 104 ∧
      Restores r t xs ∧ (∀ a v, Word m a 8 v → (∀ c ∈ xs, apart (address c) 8 a 8) →
        Word t a 8 v) := by
  induction xs generalizing pc m with
  | nil => exact ⟨m,rfl,.refl _ _ _,by simp [Restores],fun _ _ h _ => h⟩
  | cons c xs ih =>
    obtain ⟨legal,lo,hi,_⟩ := ok c List.mem_cons_self
    have w := Writes.store m (address c) 8 (r.get c.1)
    obtain ⟨t, run, writes, restore, keep⟩ := ih (pc+width c)
      (fun d hd => w.has (cells _ (List.mem_cons_of_mem _ hd)))
      (fun d hd => ok _ (List.mem_cons_of_mem _ hd)) (List.pairwise_cons.mp sep).2
    refine ⟨t,?_,(w.widen lo hi).trans writes,?_,?_⟩
    · simp only [stores, ite_true]
      rw [store (op := .sd) (r := r) (rs := 2) (rt := c.1) (k := c.2)
        (congrArg (· + BitVec.signExtend 64 c.2) hs) rfl (p.legal _ 8 legal)
        (cells c List.mem_cons_self),Option.bind_some]
      exact run
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact keep _ _ (same (cells _ List.mem_cons_self) _) (List.pairwise_cons.mp sep).1
      exact restore _ hd
    intro q v hv away
    exact keep _ _ (w.keep hv (away _ List.mem_cons_self))
      (fun d hd => away d (List.mem_cons_of_mem _ hd))

theorem pop {allowHigh : Bool} (p : Plan b allowHigh) (hs : r.get 2 = sp) (cont : Stack.Cont) (pc : PAddr)
    (xs : List Pair) (ok : ∀ c ∈ xs, valid c) (restore : Restores old m xs) :
    loads b.ram cont pc xs (pc,⟨r,m⟩) =
      cont (advance pc xs, ⟨Stack.restore old r xs,m⟩) := by
  induction xs generalizing pc r with
  | nil => rfl
  | cons c xs ih =>
    obtain ⟨legal,_,_,nz,ne,_⟩ := ok c List.mem_cons_self
    have stack : (r.set c.1 (old.get c.1)).get 2 = sp := by
      change (r.set c.1 (old.get c.1)) 2 = sp
      rw [RegMap.set_other _ _ _ _ (Ne.symm ne)]
      exact hs
    simp only [loads, ite_true]
    rw [load (op := .ld) (r := r) (rs := 2) (d := c.1) (k := c.2)
      (congrArg (· + BitVec.signExtend 64 c.2) hs) rfl (p.legal _ 8 legal)
      (restore c List.mem_cons_self) nz,Option.bind_some]
    exact ih stack (pc+width c) (fun d hd => ok _ (List.mem_cons_of_mem _ hd))
      (fun d hd => restore _ (List.mem_cons_of_mem _ hd))

end M0.Runtime.Allocation.Processors
