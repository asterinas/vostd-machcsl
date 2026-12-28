import M0.Memory.FrameMeta.Extrema.Spec
import M0.Runtime.Program

/-! Induction over the remaining records. The length, cursor and stop
pointer determine the last branch without an execution certificate. -/
namespace M0.FrameMeta.Extrema
open MachCSL M0.Early M0.Mapped M0.Regions.Normalize M0.Runtime Iris Iris.BI Iris.ProofMode

variable {xs : List Region} {x : Region} {lo hi : Nat}

theorem ofPartition (hp : Partition lo hi xs) (top : hi < 2^64) : Table xs := by
  refine ⟨?_,hp.separated⟩
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨start,n,align,page,rest⟩ := hp
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact ⟨n,start.symm ▸ align,page,Nat.lt_of_le_of_lt rest.bounds.1 top⟩
    exact ih rest y h

theorem Table.unique (t : Table xs) {a b : Region} {p : Nat} (ha : a ∈ xs) (hb : b ∈ xs)
    (pa : a.contains p) (pb : b.contains p) : a = b := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨sep,sorted⟩ := List.pairwise_cons.mp t.order
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
    · rfl
    · have := sep b mb
      unfold Region.contains at pa pb
      omega
    · have := sep a ma
      unfold Region.contains at pa pb
      omega
    exact ih ⟨fun x hx => t.entries x (List.mem_cons_of_mem _ hx),sorted⟩ ma mb

theorem Table.reserved (t : Table xs) {p : Nat} (free : usable xs p)
    (mem : x ∈ xs) (busy : x.tag ≠ 8) : ¬ x.contains p := by
  obtain ⟨a,ha,tag,hit⟩ := free
  intro h
  exact busy ((t.unique mem ha h hit) ▸ tag)

theorem Bounds.tail (h : Bounds lo hi (x::xs)) (a : Pass) :
    Bounds lo (a.result hi [x]) xs := by
  obtain ⟨sep,sorted⟩ := List.pairwise_cons.mp h.table.order
  have tab : Table xs := ⟨fun y mem => h.table.entries y (List.mem_cons_of_mem _ mem),sorted⟩
  have old : Bounds lo hi xs :=
    ⟨h.nonempty,h.fits,fun y mem => h.before y (List.mem_cons_of_mem _ mem),tab⟩
  have step : Bounds lo x.stop xs := by
    obtain ⟨_,_,_,top⟩ := h.table.entries x List.mem_cons_self
    have := h.before x List.mem_cons_self
    have := h.nonempty
    exact ⟨by unfold Region.stop; omega,top,sep,tab⟩
  cases a with
  | low => exact old
  | high =>
    simp only [Pass.result,upper]
    split <;> assumption

/-- The high pass computes the least upper bound of the seed and every
tracked end. Masked records cannot enlarge it, even at the end of a bank. -/
theorem Bounds.upper_iff (h : Bounds lo hi xs) (z : Nat) :
    upper hi xs ≤ z ↔ hi ≤ z ∧ ∀ y ∈ xs, tracked y.tag = true → y.stop ≤ z := by
  induction xs generalizing hi with
  | nil => simp [upper]
  | cons y ys ih =>
    have rest := ih (h.tail .high)
    have le := h.before y List.mem_cons_self
    have stop : hi ≤ y.stop := by unfold Region.stop; omega
    simp only [Pass.result,upper] at rest
    rw [upper,rest]
    simp only [List.forall_mem_cons]
    by_cases yes : tracked y.tag = true
    · simp only [yes,ite_true,true_implies]
      exact ⟨fun e => ⟨Nat.le_trans stop e.1,e⟩,fun e => e.2⟩
    simp [yes]

private theorem advance (p : PAddr) :
    limit p (x::xs) = limit (p+24) xs := by
  simp only [limit,List.length_cons,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  rw [BitVec.add_comm (BitVec.ofNat 64 (24*xs.length))]
  rfl

private theorem limit_ne (p : PAddr) (pos : 0 < xs.length)
    (room : p.toNat + 24*xs.length < 2^64) : p ≠ limit p xs := by
  intro he
  have eq := congrArg (fun z : PAddr => z - p) he
  dsimp only [limit] at eq
  rw [BitVec.add_comm p,BitVec.add_sub_cancel,BitVec.sub_self] at eq
  have fit : 24 * xs.length < 2^64 := Nat.lt_of_le_of_lt (Nat.le_add_left ..) room
  have nz : 0 < 24 * xs.length := Nat.mul_pos (by decide) pos
  apply Nat.ne_of_lt nz
  exact (congrArg BitVec.toNat eq).trans
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt fit))

theorem run {a : Pass} {c : Loop} (step : Step a c)
    {bank : RamBank} {m : Memory} {r : RegMap} {p : PAddr}
    (bounds : Bounds lo hi xs) (ne : xs ≠ []) (space : p.toNat + 24*xs.length < 2^64)
    (rows : Rows bank m p xs) (live : Live a r p (limit p xs) lo hi) :
    ∃ q, c.trace xs ⊆ c.sites ∧ Saved r q ∧ Live a q (limit p xs) (limit p xs) lo (a.result hi xs) ∧
      Early.run c.entry ⟨r,m⟩ (c.trace xs) bank = some (c.done,⟨q,m⟩) := by
  induction xs generalizing p r hi with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨q,sub,save,current,one⟩ := step rows.1 bounds.nonempty
      (bounds.before x List.mem_cons_self) (bounds.table.entries x List.mem_cons_self) live
    rw [advance] at current one ⊢
    by_cases last : xs = []
    · subst xs
      have eq : limit (p+24) [] = p+24 := by simp [limit]
      rw [ite_eq_left eq.symm] at one
      rw [eq] at current ⊢
      simp only [Loop.trace,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact ⟨q,sub,save,current,one⟩
    · have pos := List.length_pos_iff.mpr last
      simp only [List.length_cons] at space
      have room : (p+24).toNat + 24*xs.length < 2^64 := by
        rw [BitVec.toNat_add,show (24 : PAddr).toNat = 24 by rfl,Nat.mod_eq_of_lt (by omega)]
        omega
      have diff := limit_ne _ pos room
      rw [ite_eq_right diff] at one
      obtain ⟨t,sy,keep,final,more⟩ := ih (bounds.tail a) last room rows.2 current
      rw [show c.trace (x :: xs) = c.visit x ++ c.trace xs from rfl]
      refine ⟨t,?_,fun j hj => (keep j hj).trans (save j hj),?_,run_chain one more⟩
      · intro i h
        exact (List.mem_append.mp h).elim (fun f => sub f) (fun f => sy f)
      cases a <;> exact final

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {a : Pass} {c : Loop} (step : Step a c) (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    {bank : RamBank} {m : Memory} {r : RegMap} {p : PAddr} (within : bank.Within machine.ram)
    (bounds : Bounds lo hi xs) (ne : xs ≠ []) (space : p.toNat + 24*xs.length < 2^64)
    (rows : Rows bank m p xs) (live : Live a r p (limit p xs) lo hi) :
    (contract (GF := GF) cpu a c p lo hi xs r m).Valid phys (T cpu) cpu cfg := by
  obtain ⟨q,sub,save,final,proof⟩ := run step bounds ne space rows live
  have dy := Early.run_pathIn within cpu cfg hc _ _ _ _ _ proof
  have stat := Replay.Program.embed (ys := Early.code c.sites) dy
    (fun _ mem => List.map_subset (fun i : Site => (i.pc,i.row)) sub mem)
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence stat
  · iintro H; iexact H
  iintro H
  iexists q
  iframe H
  ipureintro
  exact ⟨save,final⟩

end M0.FrameMeta.Extrema
