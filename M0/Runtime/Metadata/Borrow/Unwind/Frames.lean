import M0.Runtime.Metadata.Borrow.Unwind.Proof

/-! Track both older walker frames through the deepest prologue,
its return, the PteScalar stores and the from_repr scratch frame. -/
namespace M0.Runtime.Metadata.Borrow.Unwind
open MachCSL LeanRV64D M0.Early Allocation
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 330000

variable {s t z u v y w out : State} {r : RegMap} {m n k : Memory} {lo : Nat}

/-- Any saved word starting at or above this address survives. -/
structure Above (lo : Nat) (m n : Memory) : Prop where
  keep : ∀ {a : PAddr} {x : PAddr}, lo ≤ a.toNat → Report.Word m a 8 x → Report.Word n a 8 x

theorem Above.trans (ab : Above lo m n) (bc : Above lo n k) : Above lo m k :=
  ⟨fun low h => bc.keep low (ab.keep low h)⟩

theorem Above.write {a : PAddr} {size : Nat} (h : Writes m n a size)
    (bound : a.toNat + size ≤ lo) : Above lo m n :=
  ⟨fun low old => h.keep old (.inl (Nat.le_trans bound low))⟩

theorem Above.push {p : PAddr} (h : Walk.Post s t) (ptr : s.regs.get 2 = p)
    (bound : Walk.callee.all (fun i =>
      decide ((physical (p + (-96) + i.2.signExtend 64)).toNat + 8 ≤ lo)) = true :=
      by decide +kernel) : Above lo s.mem t.mem := by
  constructor
  intro a x low old
  apply h.keep old
  intro item hi
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hi
  have ok := of_decide_eq_true (List.all_eq_true.mp bound i mem)
  change apart (physical (s.regs.get 2 + (-96) + i.2.signExtend 64)) 8 a 8
  rw [ptr]
  exact .inl (Nat.le_trans ok low)

theorem Above.restore {p : PAddr} (h : Above lo t.mem n) (walk : Walk.Post s t)
    (ptr : s.regs.get 2 = p)
    (bound : Walk.callee.all (fun i =>
      let va := p + (-96) + i.2.signExtend 64
      decide (legal va 8 imageBank = true ∧ lo ≤ (physical va).toNat ∧ i.1 ≠ 2)) = true :=
      by decide +kernel) : Slots s.regs n := by
  intro i hi
  obtain ⟨valid,low,neq⟩ := of_decide_eq_true (List.all_eq_true.mp bound i hi)
  have item : ((Walk.pushed s.regs).get 2 + i.2.signExtend 64,(Walk.pushed s.regs).get i.1) ∈
      Walk.writes s.regs := List.mem_map_of_mem hi
  have word := walk.saved _ item
  change Report.Word t.mem (physical (s.regs.get 2 + (-96) + i.2.signExtend 64)) 8
    ((Walk.pushed s.regs).get i.1) at word
  have old : (Walk.pushed s.regs).get i.1 = s.regs.get i.1 := by
    simp only [Walk.pushed,RegMap.get,RegMap.set,ite_eq_right neq]
  rw [ptr,old] at word
  rw [ptr]
  exact ⟨valid,h.keep low word⟩

theorem recoverSP {a b : PAddr} (h : a + (-96) = b + (-96)) : a = b := by
  have sub := congrArg (fun x : PAddr => x - (-96)) h
  simpa only [BitVec.add_sub_cancel] using sub

private theorem advanced (x : State) : (Skip.advance x 0).mem = x.mem := rfl

private def cut (sp : PAddr) := (physical (sp+24)).toNat

theorem frames {a : State} (root : Walk.Post s a) (call : Dive.Post a u) (parent : Walk.Post u v)
    (second : Dive.Second v y) (frame : Walk.Post y w)
    (done : Finish.Post y.regs (Skip.advance (Walk.atLast w) 0) out)
    (upd : Update.Post out z) (enc : Encode.Post z t) (ptr : z.regs.get 2 = localSP) :
    u.regs.get 2 = childSP ∧ Slots s.regs t.mem ∧ Finish.Ready u.regs (atExit t) := by
  have spOut := upd.stack.symm.trans ptr
  have spY := done.stack.symm.trans spOut
  have spV := second.stack.symm.trans spY
  have spU : u.regs.get 2 = childSP := by
    rw [parent.regs] at spV
    exact recoverSP spV
  have spS : s.regs.get 2 = rootSP := by
    have spA := call.stack.symm.trans spU
    rw [root.regs] at spA
    exact recoverSP spA
  have after : Above (cut localSP) out.mem t.mem := by
    refine (Above.write upd.writes ?_).trans (Above.write enc.writes ?_)
    · rw [spOut]; decide +kernel
    rw [Encode.slot,Encode.localSP,ptr]; decide +kernel
  have same : out.mem = w.mem := by
    rw [done.mem,advanced,(Walk.lastCursor second frame).2.2.2]
  rw [same] at after
  have deep : Above (cut localSP) v.mem t.mem := by
    rw [← second.mem]
    exact (Above.push (lo := cut localSP) frame spY).trans after
  have older : Above (cut childSP) a.mem v.mem := by
    rw [← call.mem]
    exact Above.push parent spU
  have lower : Above (cut childSP) v.mem t.mem :=
    ⟨fun low old => deep.keep (Nat.le_trans (by decide +kernel) low) old⟩
  have recent := deep.restore parent spU
  refine ⟨spU,(older.trans lower).restore root spS,?_⟩
  apply Slots.ready (t := atExit t) recent
  change t.regs.get 2 = _
  rw [enc.stack,ptr,spU]
  rfl

end M0.Runtime.Metadata.Borrow.Unwind
