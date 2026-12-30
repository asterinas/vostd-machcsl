import M0.Runtime.Metadata.Borrow.Spec
import M0.Code.Block

/-! One decoder for contiguous SD sequences with any base register and
instruction width. Stack saves and page-cache writes use the same proof. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL LeanRV64D M0.Bare M0.Early Allocation

set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

def install (m : Memory) : Stores → Memory
  | [] => m
  | (v,x) :: xs => install (put (physical v) 8 x m) xs

def CanStore (m : Memory) (xs : Stores) : Prop :=
  ∀ v ∈ xs.map Prod.fst, legal v 8 imageBank = true ∧ Has m (physical v) 8

variable {m : Memory} {us vs : Stores}

theorem install_append (m : Memory) (us vs : Stores) :
    install m (us ++ vs) = install (install m us) vs := by
  induction us generalizing m with
  | nil => rfl
  | cons u us ih => exact ih _

theorem installed (m : Memory) (xs : Stores) : Shape m (install m xs) := by
  induction xs generalizing m with
  | nil => exact .refl _
  | cons u us ih => exact (Shape.put _ _ _ _).trans (ih _)

theorem preserve (xs : Stores) {a k v} (h : Report.Word m a k v)
    (away : ∀ item ∈ xs, apart (physical item.1) 8 a k) :
    Report.Word (install m xs) a k v := by
  induction xs generalizing m with
  | nil => exact h
  | cons u us ih =>
    obtain ⟨sep,rest⟩ := List.forall_mem_cons.mp away
    exact ih (other h sep _) rest

theorem CanStore.split (h : CanStore m (us ++ vs)) :
    CanStore m us ∧ CanStore (install m us) vs := by
  unfold CanStore at *
  rw [List.map_append] at h
  refine ⟨fun v hv => h v (List.mem_append_left _ hv),?_⟩
  intro v hv
  have g := h v (List.mem_append_right _ hv)
  exact ⟨g.1,(installed m us).has g.2⟩

theorem saved (h : CanStore m us) (sep : (us.map Prod.fst).Pairwise disjoint) :
    ∀ x ∈ us, Report.Word (install m us) (physical x.1) 8 x.2 := by
  induction us generalizing m with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨diff,rest⟩ := List.pairwise_cons.mp sep
    intro y hy
    rcases List.mem_cons.mp hy with rfl | below
    · apply preserve xs (same (h _ List.mem_cons_self).2 _)
      exact fun z hz => diff _ (List.mem_map_of_mem hz)
    exact ih (CanStore.split (us := [x]) (vs := xs) h).2 rest y below

open M0.Early.Instruction (execute)

def assignmentsAt (base : BitVec 5) (r : RegMap) (xs : Saves) : Stores :=
  xs.map fun x => (r.get base + x.2.signExtend 64, r.get x.1)

def storeOpsFor (base : BitVec 5) (stride : Nat) (pc : PAddr) : Saves → List Instruction
  | [] => []
  | c :: cs => ⟨pc,pc+BitVec.ofNat 64 stride,.store .sd base c.1 c.2⟩ ::
    storeOpsFor base stride (pc+BitVec.ofNat 64 stride) cs

abbrev storeOpsAt := storeOpsFor 2
abbrev storeOps := storeOpsAt 2

theorem writeAt (base : BitVec 5) (stride : Nat) {pc : PAddr} {ops : List Instruction} {r : RegMap} {xs : Saves}
    (h : CanStore m (assignmentsAt base r xs)) :
    execute imageBank pc ⟨r,m⟩ (storeOpsFor base stride pc xs ++ ops) =
      execute imageBank (pc + BitVec.ofNat 64 (xs.length * stride))
        ⟨r,install m (assignmentsAt base r xs)⟩ ops := by
  induction xs generalizing m pc with
  | nil => simp [storeOpsFor,assignmentsAt,install]
  | cons c xs ih =>
    obtain ⟨ok,slot⟩ := h _ List.mem_cons_self
    have tail := (CanStore.split (us := assignmentsAt base r [c]) (vs := assignmentsAt base r xs) h).2
    rw [storeOpsFor,List.cons_append,execute,ite_eq_left rfl]
    rw [store (op := .sd) (r := r) (rs := base) (rt := c.1) (k := c.2)
      rfl rfl ok slot,Option.bind_some]
    refine (ih (pc := pc+BitVec.ofNat 64 stride) tail).trans ?_
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ stride,BitVec.ofNat_add,BitVec.add_assoc]
    rfl

theorem pushAt (stride : Nat) {pc : PAddr} {ops : List Instruction} {r : RegMap} {xs : Saves}
    (h : CanStore m (assignments r xs)) :
    execute imageBank pc ⟨r,m⟩ (storeOpsAt stride pc xs ++ ops) =
      execute imageBank (pc + BitVec.ofNat 64 (xs.length * stride))
        ⟨r,install m (assignments r xs)⟩ ops :=
  writeAt 2 stride (xs := xs) h

theorem push {pc : PAddr} {ops : List Instruction} {r : RegMap} {xs : Saves}
    (h : CanStore m (assignments r xs)) :
    execute imageBank pc ⟨r,m⟩ (storeOps pc xs ++ ops) =
      execute imageBank (pc + BitVec.ofNat 64 (xs.length * 2))
        ⟨r,install m (assignments r xs)⟩ ops :=
  pushAt 2 h

end M0.Runtime.Metadata.Borrow
