import M0.Runtime.Geometry.DecodeRoute

/-! Recover the offset, length and both big-endian values of the memory
tuple from successful firmware resource discovery. Bound the field by
the original structure block even when a different node is being read. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.DecodeRoute
open MachCSL M0.Early M0.Runtime.Allocation
open M0.Runtime.Fdt

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

private def safe (stop : Nat) (node : Fdt.Node) : Prop :=
  ∀ p, node.get "reg" = some p → p.off + p.len ≤ stop

private theorem closed {t u : PartialTree} {node : Fdt.Node} {parents : List Fdt.Node}
    (h : Fdt.close t node parents = some u) :
    u.memory = t.memory ∨ u.memory = some node := by
  unfold Fdt.close at h
  split at h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .inl rfl
  · split at h
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact .inl rfl
    split at h
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact .inr rfl
    cases h
    exact .inl rfl
  · split at h <;> cases h <;> exact .inl rfl
  cases h
  exact .inl rfl

private theorem walkBound {dt : File} {h : Header} {tree : Tree} {fuel pos : Nat}
    {stack : List Fdt.Node} {t : PartialTree}
    (hw : walk dt h pos stack t fuel = some tree)
    (hs : ∀ n ∈ stack, safe h.stop n)
    (ht : ∀ n, t.memory = some n → safe h.stop n) :
    safe h.stop tree.memory := by
  induction fuel generalizing pos stack t with
  | zero => contradiction
  | succ fuel ih =>
    unfold Fdt.walk at hw
    obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
    split at hw
    · obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      apply ih hw _ ht
      intro n hn
      rcases List.mem_cons.mp hn with rfl | old
      · intro p prop
        contradiction
      exact hs n old
    · cases stack with
      | nil => contradiction
      | cons n ns =>
        obtain ⟨u,hc,hw⟩ := Option.bind_eq_some_iff.mp hw
        apply ih hw (fun m hm => hs m (List.mem_cons_of_mem _ hm))
        intro q hq
        rcases closed hc with same|new
        · exact ht q (same.symm.trans hq)
        obtain rfl := Option.some.inj (new.symm.trans hq)
        exact hs _ List.mem_cons_self
    · cases stack with
      | nil => contradiction
      | cons n ns =>
        obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
        obtain ⟨_,good,hw⟩ := Option.bind_eq_some_iff.mp hw
        obtain ⟨key,_,hw⟩ := Option.bind_eq_some_iff.mp hw
        obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
        apply ih hw _ ht
        intro m hm
        rcases List.mem_cons.mp hm with rfl|old
        · intro p prop
          simp only [Fdt.Node.get,List.lookup] at prop
          split at prop
          · cases prop
            unfold guard at good
            split at good
            · rename_i yes
              exact of_decide_eq_true ((Bool.and_eq_true _ _).mp yes).1
            contradiction
          exact hs n List.mem_cons_self p prop
        exact hs _ (List.mem_cons_of_mem _ old)
    · exact ih hw hs ht
    · obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨_,hm,hw⟩ := Option.bind_eq_some_iff.mp hw
      cases hw
      exact ht _ hm
    contradiction

private theorem headerBound {dt : File} {h : Header} (hh : Fdt.header dt = some h) :
    h.stop ≤ dt.size := by
  unfold Fdt.header at hh
  obtain ⟨_,_,hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨_,_,hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨_,ok,hh⟩ := Option.bind_eq_some_iff.mp hh
  cases hh
  unfold guard at ok
  split at ok
  · rename_i yes
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    dsimp only
    omega
  contradiction

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {firmware : Nat}

def offset (dt : File) : Option Nat := do
  let tree ← Fdt.parse dt
  let mem ← tree.memory.get "reg"
  return mem.off

theorem field (i : Input machine dt pa firmware) :
    ∃ j, offset dt = some j ∧ Field i.config dt j := by
  obtain ⟨tree,parse,res⟩ := Option.bind_eq_some_iff.mp i.decoded
  obtain ⟨h,head,walk⟩ := Option.bind_eq_some_iff.mp parse
  have safeMem := walkBound walk (by simp) (by simp)
  unfold Fdt.resources at res
  obtain ⟨w,layout,res⟩ := Option.bind_eq_some_iff.mp res
  obtain ⟨_,_,res⟩ := Option.bind_eq_some_iff.mp res
  obtain ⟨mem,get,res⟩ := Option.bind_eq_some_iff.mp res
  obtain ⟨_,valid,res⟩ := Option.bind_eq_some_iff.mp res
  have n : mem.len = w.length := by
    unfold guard at valid
    split at valid
    · exact beq_iff_eq.mp (by assumption)
    contradiction
  have bound := Nat.le_trans (safeMem mem get) (headerBound head)
  rw [n] at bound
  have eq : i.resources.ram = ⟨Fdt.be dt mem.off w.address.bytes,
      Fdt.be dt (mem.off+w.address.bytes) w.size.bytes⟩ :=
    congrArg Resources.ram (Option.some.inj res).symm
  have spec : Field i.config dt mem.off := by
    rw [← Fdt.memoryWidths_eq parse layout] at bound eq
    exact ⟨rfl,bound,(congrArg RamBank.base eq).symm,(congrArg RamBank.size eq).symm⟩
  refine ⟨mem.off,?_,spec⟩
  exact Option.bind_eq_some_iff.mpr ⟨tree,parse,Option.bind_eq_some_iff.mpr ⟨mem,get,rfl⟩⟩

/-- Read the two fields at the exact file offset selected by the
firmware parser. The iterator itself is the caller's output boundary. -/
theorem fromInput (i : Input machine dt pa firmware) {s : State}
    (p : Plan i.config allowHigh) (mapped : pa.toNat + dt.size ≤ 2^39)
    (h : Source i.config dt ((offset dt).getD 0) s) :
    ∃ t, program.run i.config.ram DecodeStart.pc s (blocks (Fdt.memoryWidths dt)) = some (KA.reservations,t) ∧
      Done i.config s.mem t := by
  obtain ⟨j,hj,f⟩ := field i
  rw [hj] at h
  exact run p (by rw [i.address]; exact mapped) f h

end M0.Runtime.Geometry.DecodeRoute
