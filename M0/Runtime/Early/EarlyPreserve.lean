import M0.Boot.Live
import M0.Runtime.Early.EarlyObserve

/-! Preserve a live register across a checked schedule. Each distinct
basic block needs to be checked just once, regardless of loop counts. -/
namespace M0.Early
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 2000000

def simpleKeeps (k : Reg) : Bare.Op → Bool
  | .auipc d _ | .lui d _ | .addi d .. | .ori d .. | .slli d .. | .srli d ..
  | .add d .. | .sub d .. | .and d .. => k != d
  | .branch .. | .sd .. => true
  | .explicit .. => false

def coreKeeps (k : Reg) : Action → Bool
  | .simple op => simpleKeeps k op
  | .andi d .. | .xor d .. | .or d .. | .jalr d .. | .ld d .. => k != d
  | .sd .. | .fence .. => true

def Act.keeps (k : Reg) : Act → Bool
  | .core a => coreKeeps k a
  | .alu d .. | .load _ d .. | .jump d .. => k != d
  | .store .. => true

private theorem get_other {k d : Reg} (r : RegMap) (v : Addr) (hne : (k != d) = true) :
    (r.set d v).get k = r.get k := by
  simp only [RegMap.get, RegMap.set_other r d k v (bne_iff_ne.mp hne)]

private theorem simple_preserves {pc npc pf : Addr} {k : Reg} {r : RegMap}
    {t : Block.State} {op : Bare.Op} (hk : simpleKeeps k op = true)
    (h : computeSimple pc npc r [] op = some (pf,t)) : t.regs.get k = r.get k := by
  cases op <;> simp only [simpleKeeps,computeSimple,withWord_eq] at hk h
  all_goals try contradiction
  all_goals split at h
  all_goals try contradiction
  all_goals obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  all_goals first | rfl | exact get_other _ _ hk

private theorem core_preserves {bank : RamBank} {pc npc pf : Addr} {k : Reg} {r : RegMap}
    {t : Block.State} {a : Action} (hk : coreKeeps k a = true)
    (h : a.compute pc npc r [] bank = some (pf,t)) : t.regs.get k = r.get k := by
  cases a with
  | simple op => exact simple_preserves (op := op) hk h
  | _ =>
    simp only [coreKeeps,Action.compute,checkedWrite,withWord_eq,Block.lookup,
      Option.map_none] at h hk
    all_goals split at h
    all_goals try contradiction
    all_goals obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    all_goals first | rfl | exact get_other _ _ hk

theorem Act.preserves {bank : RamBank} {k : Reg} {pc npc pf : Addr} {s t : State} {a : Act}
    (hk : a.keeps k = true) (h : a.run pc npc s bank = some (pf,t)) :
    t.regs.get k = s.regs.get k := by
  cases a with
  | core a =>
    rw [run] at h
    obtain ⟨⟨p,u⟩,hu,he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_,rfl⟩ := Prod.mk.inj he
    exact core_preserves hk hu
  | alu d op =>
    rw [run] at h
    split at h
    · contradiction
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact get_other _ _ hk
  | load op d rs off =>
    rw [run] at h
    obtain ⟨u,hu,he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_,rfl⟩ := Prod.mk.inj he
    rw [Load.run,withWord_eq] at hu
    split at hu
    case isFalse => contradiction
    obtain ⟨⟨v,m⟩,_,rfl⟩ := Option.map_eq_some_iff.mp hu
    exact get_other _ _ hk
  | store op rs rt off =>
    rw [run] at h
    obtain ⟨u,hu,he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_,rfl⟩ := Prod.mk.inj he
    rw [Store.run,withWord_eq] at hu
    split at hu
    case isFalse => contradiction
    obtain ⟨⟨v,m⟩,_,rfl⟩ := Option.map_eq_some_iff.mp hu
    rfl
  | jump d off =>
    rw [run] at h
    dsimp only at h
    split at h
    case isFalse => contradiction
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    split
    · rfl
    exact get_other _ _ hk

def keeps (k : Reg) (xs : List Site) : Bool := xs.all fun i => i.act.keeps k

theorem keeps_replay {k : Reg} {table : Blocks} (h : keeps k table.flatten = true)
    (idx : List Nat) : keeps k (replay table idx) = true := by
  exact List.all_eq_true.mpr fun _ hi =>
    List.all_eq_true.mp h _ (replay_mem table idx hi)

theorem run_preserves {bank : RamBank} {k : Reg} {pc pf : Addr} {s t : State} {xs : List Site}
    (hk : keeps k xs = true) (h : run pc s xs bank = some (pf,t)) :
    t.regs.get k = s.regs.get k := by
  induction xs generalizing pc s with
  | nil =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | cons i xs ih =>
    rw [run] at h
    split at h
    case isFalse => contradiction
    obtain ⟨⟨q,u⟩,hu,ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (show
      (i.act.keeps k && keeps k xs) = true from hk)
    exact (ih hb ht).trans (Act.preserves ha hu)

/-- Strengthen an existing observation without re-evaluating its trace. -/
theorem observe_preserves {α : Type} {k : Reg} {pc pf : Addr} {s : State} {xs : List Site}
    {f g : State → Option α} {out : α} (hk : keeps k xs = true)
    (h : observe pc s xs pf f = some out)
    (strengthen : ∀ t, t.regs.get k = s.regs.get k → f t = some out → g t = some out) :
    observe pc s xs pf g = some out := by
  unfold observe at h ⊢
  cases he : run pc s xs with
  | none => rw [he] at h; contradiction
  | some p =>
    obtain ⟨p,t⟩ := p
    rw [he] at h
    simp only at h ⊢
    split at h
    case isFalse => contradiction
    rename_i hp
    rw [ite_eq_left hp]
    exact strengthen t (run_preserves hk he) h

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem observe_path_live {α : Type} (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    {k : Reg} {pc pf : Addr} {s : State} {xs : List Site}
    {check : State → Option α} {out : α} {Q : IProp GF}
    (hk : keeps k xs = true) (h : observe pc s xs pf check = some out)
    (post : ∀ t : State, t.regs.get k = s.regs.get k → check t = some out → t.own cpu ⊢ Q) :
    path cpu c pc (s.own cpu) (code xs) pf Q := by
  unfold observe at h
  cases he : run pc s xs with
  | none => rw [he] at h; contradiction
  | some p =>
    obtain ⟨p,t⟩ := p
    simp only [he,checkWord_eq] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    subst pf
    exact (run_path cpu c hc _ _ _ _ _ he).consequence .rfl
      (post t (run_preserves hk he) h)

/-- Check the write set once on the static code. The result applies
to any successful execution, irrespective of the input memory. -/
def keepsRegs (ks : List Reg) (xs : List Site) := ks.all fun k => keeps k xs

omit [CurCtx] in
theorem replay_preserves {ks : List Reg} {table : Blocks} (idx : List Nat)
    {pc pf : Addr} {s t : State} (hk : keepsRegs ks table.flatten = true)
    (h : run pc s (replay table idx) = some (pf,t)) : PreservesRegs ks s.regs t.regs := by
  intro k hmem
  exact run_preserves (keeps_replay (List.all_eq_true.mp hk k hmem) idx) h

/-- Keep the bootstrap CPU's base jointly with a partial observation.
Nothing about gp is assumed of the post-state. -/
theorem observe_boot {α : Type} (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    {pc pf : Addr} {s : State} {xs : List Site}
    {check : State → Option α} {out : α} {Q : IProp GF}
    (h : observe pc s xs pf check = some out)
    (hg : bootGP s.regs) (hk : keeps 3 xs = true)
    (post : ∀ t : State, bootGP t.regs → check t = some out → t.own cpu ⊢ Q) :
    path cpu c pc (s.own cpu) (code xs) pf Q :=
  observe_path_live cpu hc hk h fun t he => post t (he.trans hg)

end M0.Early
