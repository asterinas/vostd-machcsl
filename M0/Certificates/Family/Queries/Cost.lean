import M0.Certificates.Family.Queries

/-! The three file checks have an equivalent specification using a
single ordinary run. Neither the batching policy nor a list of cut
states appears on the right hand side of `scheduled_eq`. -/
namespace M0.Runtime.Reloc.Family.Queries
open MachCSL Pattern.Sweep

set_option maxHeartbeats 3200000

def visits (k : Kind) (xs : List Pattern.Form) :=
  (xs.map (fun f => blocks k f + 4)).sum

/-- Each kind includes a four-block link after the last node.
The actual transition costs 114 blocks, leaving 106 to add here. -/
def traversal (x : Names) := visits .cpu x.cpus + visits .core x.cores + 106

def count (x : Names) : Search → Nat
  | .arguments => 5534 + 2 * traversal x + 2 * x.rootBlocks .chosen + lookupBlocks true x.chosen + lookupBlocks false x.chosen
  | .reservations => 5384 + x.chosenTail false + x.chosenTail true + 2 * traversal x + x.rootBlocks .memory + x.rootBlocks .reserved +
      2 * prefixBlocks x.chosen + x.afterBlocks false + x.afterBlocks true
  | .initramfs => 2770 + traversal x + x.rootBlocks .chosen + lookupBlocks false x.chosen

theorem batches_cost (k : Kind) (xs : List Pattern.Form) (ne : xs ≠ []) :
    (batches k xs).sum + 4 = visits k xs := by
  match xs with
  | [] => contradiction
  | f::fs =>
    let xs := f::fs
    let group := xs.take batchSize
    let tail := xs.drop batchSize
    have split : visits k xs = visits k group + visits k tail := by
      unfold visits group tail
      rw [← List.sum_append,← List.map_append,List.take_append_drop]
    have enough : 4 ≤ visits k group := by
      simp only [visits,group,xs,batchSize,List.take_succ_cons,List.map_cons,List.sum_cons]
      omega
    rw [batches,List.sum_cons]
    change visits k group - 4 + (if tail.isEmpty then [] else 4 :: batches k tail).sum + 4 =
      visits k xs
    by_cases empty : tail = []
    · rw [ite_eq_left (by simp [empty]),List.sum_nil,split,empty]
      have zero : visits k [] = 0 := rfl
      omega
    · have rest := batches_cost k tail empty
      rw [ite_eq_right (by simpa using empty),List.sum_cons,split]
      omega
termination_by xs.length
decreasing_by simp [batchSize]; omega

theorem ordinary_cost (n : Nat) : (ordinary n).sum = n := by
  rw [ordinary,List.sum_append,List.sum_replicate_nat]
  split <;> simp only [List.sum_nil,List.sum_cons] <;> omega

theorem pass_cost (x : Names) (a : x.cpus ≠ []) (b : x.cores ≠ []) :
    (pass x).sum = traversal x := by
  have cpu := batches_cost .cpu x.cpus a
  have core := batches_cost .core x.cores b
  simp only [pass,traversal,List.sum_append,List.sum_cons,List.sum_nil]
  omega

theorem path_cost (x : Names) (s : Search) (a : x.cpus ≠ []) (b : x.cores ≠ []) :
    (path x s).sum = count x s := by
  cases s <;> simp only [path,count,List.sum_append,ordinary_cost,pass_cost x a b] <;> omega

variable [w : Stack.Window]

private theorem run_split (h : Mask) (d : Data) (pc : PAddr) (s : Model) (m n : Nat) :
    Family.run h d pc s (m+n) =
      (Family.run h d pc s m).bind (fun q => Family.run h d q.1 q.2 n) := by
  induction m generalizing pc s with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add,Family.run,Family.run]
    cases Family.step h d pc s with
    | none => rfl
    | some t => exact ih _ _

theorem advance_split (h : Mask) (d : Data) (c : Cut) (m n : Nat) :
    Family.advance h d c (m+n) =
      (Family.advance h d c m).bind (fun q => Family.advance h d q n) := by
  unfold Family.advance
  rw [run_split]
  cases Family.run h d c.pc c.model m with
  | none => rfl
  | some t =>
    obtain ⟨pc,s⟩ := t
    simp only [Option.bind_some,Option.map_some,Cut.thaw]
    rfl

theorem replay_eq (pick : Cut → SiteProof w) (dt : File) (d : Data) (c : Cut) (ns : List Nat) :
    replay pick dt d c ns = Family.advance (scanMask dt) d c ns.sum := by
  induction ns generalizing c with
  | nil => rfl
  | cons n ns ih =>
    rw [replay,advance_eq,List.sum_cons,advance_split]
    simp only [ih]

theorem scheduled_eq (pick : Cut → SiteProof w) (dt : File) (d : Data) (c : Cut)
    (s : Search) (post : Cut → Bool) :
    reached pick dt d c (schedule dt s) post =
      (names dt).any (fun x => (Family.advance (scanMask dt) d c (count x s)).any post) := by
  rw [reached,replay_eq,schedule]
  cases h : names dt with
  | none => rfl
  | some x =>
    have nonempty : x.cpus ≠ [] ∧ x.cores ≠ [] := by
      unfold names at h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      obtain ⟨_,g,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      unfold guard at g
      split at g
      · rename_i good
        simpa using good
      · contradiction
    have present : (path x s).isEmpty = false := by
      have cost := path_cost x s nonempty.1 nonempty.2
      by_cases nil : path x s = []
      · rw [nil,List.sum_nil] at cost
        cases s <;> simp only [count] at cost <;> omega
      · simpa using nil
    simp only [Option.map_some,Option.getD_some,Option.any_some,present,Bool.not_false,
      Bool.true_and,path_cost x s nonempty.1 nonempty.2]

end M0.Runtime.Reloc.Family.Queries
