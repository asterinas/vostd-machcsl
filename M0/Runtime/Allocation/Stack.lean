import M0.Runtime.Allocation.Seed

/-! The compiled function saves ten doublewords before the branch on
the number of APs. A single proof covers the sequence of stack stores. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def framePA := KA.highPA callerSP
def Stack (m : Memory) := ∀ i < 10, Has m (wordAt framePA i) 8
def stackRegs : List (Reg × BitVec 12) :=
  [(1,72), (8,64), (9,56), (18,48), (19,40), (20,32), (21,24), (22,16),
    (23,8), (24,0)]

namespace Stack

abbrev Cont := PAddr × State → Option (PAddr × State)

def saves (bank : RamBank) (finish : Cont) :
    PAddr → List (Reg × BitVec 12) → Cont
  | _, [] => finish
  | pc, c :: cs => fun s => if s.1 = pc then
      (Act.run pc (pc+2) s.2 (.store .sd 2 c.1 c.2) bank).bind (saves bank finish (pc+2) cs)
    else none

abbrev valid (off : BitVec 12) :=
  let va := callerSP + BitVec.signExtend 64 off
  legal va 8 imageBank = true ∧ ∃ i : Fin 10, physical va = wordAt framePA i.val

theorem valid_regs : ∀ c ∈ stackRegs, valid c.2 := by
  simp only [stackRegs, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  decide +kernel

variable {b : BootConfig} {r : RegMap} {m t : Memory}

def address (c : Reg × BitVec 12) := physical (callerSP + BitVec.signExtend 64 c.2)
def Slots (r : RegMap) (m : Memory) (xs : List (Reg × BitVec 12)) :=
  ∀ c ∈ xs, Report.Word m (address c) 8 (r.get c.1)

def Restores (r : RegMap) (m : Memory) := Slots (r.set 2 callerSP) m stackRegs

theorem saved {allowHigh : Bool} (p : Plan b allowHigh) (sp : r.get 2 = callerSP) (finish : Cont) (pc : PAddr)
    (h : Stack m) (xs : List (Reg × BitVec 12)) (ok : ∀ c ∈ xs, valid c.2)
    (sep : xs.Pairwise fun c d => apart (address d) 8 (address c) 8) :
    ∃ t, saves b.ram finish pc xs (pc,⟨r,m⟩) =
      finish (pc + BitVec.ofNat 64 (xs.length * 2),⟨r,t⟩) ∧ Writes m t framePA 80 ∧
      Slots r t xs ∧ (∀ a v, Report.Word m a 8 v → (∀ c ∈ xs, apart (address c) 8 a 8) →
        Report.Word t a 8 v) := by
  induction xs generalizing pc m with
  | nil => exact ⟨m, by simp [saves], .refl _ _ _,by simp [Slots],fun _ _ h' _ => h'⟩
  | cons c xs ih =>
    obtain ⟨legal, ⟨i,hi⟩, eq⟩ := ok c List.mem_cons_self
    let v := Store.value .sd (r.get c.1)
    have w := Writes.store m (wordAt framePA i) 8 v
    have addr := wordAt_eq (a := framePA) (i := i) (by
      have : framePA.toNat < 2^32 := by decide +kernel
      omega)
    obtain ⟨t, rest, writes, slots, keep⟩ := ih (pc+2) (fun j hj => w.has (h j hj))
      (fun d hd => ok _ (List.mem_cons_of_mem _ hd)) (List.pairwise_cons.mp sep).2
    have a : address c = wordAt framePA i := eq
    refine ⟨t, ?_, (w.widen (by omega) (by omega)).trans writes, ?_, ?_⟩
    case refine_2 =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · apply keep _ _ _ (List.pairwise_cons.mp sep).1
        rw [a]
        exact same (h i hi) _
      exact slots d hd
    case refine_3 =>
      intro q val hv away
      apply keep _ _ _ (fun d hd => away d (List.mem_cons_of_mem _ hd))
      exact w.keep hv (a ▸ away c List.mem_cons_self)
    simp only [saves, ite_true]
    rw [store (op := .sd) (r := r) (rs := 2) (rt := c.1) (k := c.2)
      (congrArg (· + BitVec.signExtend 64 c.2) sp) eq (p.legal _ 8 legal) (h i hi), Option.bind_some]
    refine rest.trans ?_
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm _ 2, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

theorem push {allowHigh : Bool} (p : Plan b allowHigh) (sp : r.get 2 = KernelInit.linked.second) (h : Stack m) :
    ∃ t, program.step b.ram KA.copyBsp ⟨r,m⟩ =
      suffixRun copyBsp_at0 11 b.ram ((rv_pc% KA.copyBsp [11]),⟨r.set 2 callerSP,t⟩) ∧
      Writes m t framePA 80 ∧ Restores r t := by
  have eq :
      program.step b.ram KA.copyBsp ⟨r.set 2 KernelInit.linked.second,m⟩ =
        saves b.ram (suffixRun copyBsp_at0 11 b.ram) (rv_pc% KA.copyBsp [1]) stackRegs
          ((rv_pc% KA.copyBsp [1]), ⟨(r.set 2 KernelInit.linked.second).set 2 callerSP,m⟩) := by
    kernel_rfl
  rw [set_known _ _ _ sp] at eq
  obtain ⟨t, run, w, slots, _⟩ := saved p (r := r.set 2 callerSP) rfl (suffixRun copyBsp_at0 11 b.ram)
    (rv_pc% KA.copyBsp [1]) h stackRegs valid_regs (by decide +kernel)
  exact ⟨t,eq.trans run,w,slots⟩

theorem fields {arena : Pools.Arena} {tail upper : PAddr} (w : Writes m t framePA 80)
    (h : Fields arena m tail 0 upper) : Fields arena t tail 0 upper := by
  refine ⟨w.has h.stack, w.whole h.whole, w.keep h.flag ?_, w.keep h.active ?_,
    w.keep h.base ?_, w.keep h.limit ?_, w.keep h.second ?_, w.keep h.high ?_,
    w.keep h.cursor ?_, w.keep h.last ?_⟩
  all_goals decide +kernel

theorem template (w : Writes m t framePA 80) (h : Template m) : Template t := by
  obtain ⟨v,hv,hz⟩ := h.id
  exact ⟨w.keep h.relocated (by decide +kernel), w.keep h.mode (by decide +kernel),
    v,w.keep hv (by decide +kernel),hz⟩

end Stack
end M0.Runtime.Allocation
