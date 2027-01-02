import M0.Runtime.Kspace.Table.Boot.Client

/-! Repeated calls through allocator trait objects may use any checked
constant in the ELF. The first lookup, the transfers and both releases
preserve that entire region. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {tree : Tree.Model}
    {a sp : PAddr} {x : BitVec 32}

theorem constantRange {q : PAddr} {k} (inside : (constants img).covers q k = true) :
    initRoPA.toNat ≤ q.toNat ∧ q.toNat + k ≤ initRoPA.toNat + initRoSize :=
  View.inside_iff.mpr inside

theorem readOnly (h : Refill.Result img b s u) {y}
    (out : Refill.Returned b u v y (Refill.freeBefore b))
    (dispatch : Dispatch.Post v t (Refill.success b)) : ReadOnly img t.mem := by
  obtain ⟨l,j,w,issue,balance,progress⟩ := h.trace
  have intact : Writes j.mem u.mem initStackPA initStackSize := balance.mem ▸ progress.stack
  obtain ⟨_,_,_,step,done⟩ := out.trace
  obtain ⟨_,miss,lookup⟩ := issue.search.trace
  rw [dispatch.mem]
  intro q k inside
  obtain ⟨lo,hi⟩ := constantRange inside
  have bound : q.toNat + k ≤ Input.Tail.apPA.toNat := Nat.le_trans hi (by decide +kernel)
  have gap {a n} (ok : apart a n initRoPA initRoSize := by decide +kernel) :
      apart a n q k := by
    unfold apart at *
    omega
  have first := lookup.keep (miss.service.ro inside) (gap) (gap) (gap)
  have body := issue.keep first ⟨gap,gap,gap,gap,bound⟩
  have copied := step.shared (intact.keep body gap) ⟨Nat.le_trans (by decide +kernel) lo,gap,gap,bound,gap⟩
  exact done.keep copied gap gap gap ⟨gap,gap⟩

theorem constantsAfter {m n : Memory} {q : PAddr} {k} (old : ReadOnly img m)
    (store : Writes m n q k) (sep : apart q k initRoPA initRoSize := by decide +kernel) :
    ReadOnly img n := by
  intro addr len inside
  obtain ⟨lo,hi⟩ := constantRange inside
  exact store.keep (old inside) (by unfold apart at sep ⊢; omega)

theorem client (p : Plan b) (all : Input.mappedAll b) (ordinary : ¬ Refill.recursive b)
    (hit : Refill.granted b) (history : Input.allocatorPost img b s u r tree)
    (h : Refill.Complete img b u t) :
    Captured.Supply b (Mapping.remaining b) r ∧
      ReadOnly img t.mem ∧ ∃ x, Client b t (Refill.block b) Next.tableSP x := by
  obtain ⟨src,supply,x,counter⟩ := Refill.origin p all history
  obtain ⟨mid,trace,post⟩ := h
  rw [Refill.Outcome,ite_eq_right ordinary] at post
  obtain ⟨v,y,out,_,dispatch⟩ := post
  exact ⟨supply,readOnly trace out dispatch,x,delivered p src counter hit trace out dispatch⟩

end M0.Runtime.Kspace.Table.Boot
