import M0.DeviceTree.Iterator.Nop

/-! Skip arbitrarily many complete NOP tokens. A successful run only
updates the cursor pair in the caller's frame. -/
namespace M0.Runtime.Iterator
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites read_write read_away)
open M0.Runtime.Node.Property (Slice Reader address token available_eq loadSlot)

set_option maxHeartbeats 2800000
set_option maxRecDepth 65536

variable [win : Stack.Window]
variable {r u : RegMap} {st : Bytes} {m : Memory} {pa : PAddr} {dt : File}
  {sp out cursor j tok : Nat}


inductive Skipped (dt : File) : Nat → Nat → Prop
  | done (k) : Skipped dt k k
  | step {j k} : token dt j = 4 → Skipped dt (j+4) k → Skipped dt j k

variable {k : Nat}

omit win in
theorem Skipped.bounds (skip : Skipped dt j k) (room : k+4 ≤ Fdt.word dt 36)
    (direct : Direct (token dt k)) :
    j+4 ≤ Fdt.word dt 36 ∧ (Direct (token dt j) ∨ token dt j = 4) := by
  induction skip with
  | done => exact ⟨room,.inl direct⟩
  | step h _ ih => exact ⟨by have := (ih room direct).1; omega,.inr h⟩

def terminal (dt : File) (allowed : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => false
  | pos, fuel+1 =>
    allowed pos && decide (pos+4 ≤ Fdt.word dt 36) &&
      (token dt pos == 2 || (token dt pos == 4 && terminal dt allowed (pos+4) fuel))

def endCheck (dt : File) (pos : Nat) (allowed : Nat → Bool := fun _ => true) :=
  terminal dt allowed pos ((Fdt.word dt 36 - pos) / 4)

omit win in
theorem endCheck.sound (h : endCheck dt j = true) :
    ∃ k, Skipped dt j k ∧ k+4 ≤ Fdt.word dt 36 ∧ token dt k = 2 := by
  unfold endCheck at h
  generalize (Fdt.word dt 36 - j) / 4 = fuel at h
  induction fuel generalizing j with
  | zero => contradiction
  | succ fuel ih =>
    simp only [terminal,Bool.true_and,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases h with ⟨room,stop | ⟨nop,more⟩⟩
    · exact ⟨j,.done _,room,stop⟩
    obtain ⟨k,steps,room',stop⟩ := ih more
    exact ⟨k,.step nop steps,room',stop⟩

def Away (st s : Bytes) (cursor : Nat) : Prop :=
  ∀ i, (i < cursor ∨ cursor+16 ≤ i) → s i = st i

omit win in
theorem Nop.away (st : Bytes) (cursor : Nat) (v len : PAddr) :
    Away st (replace st cursor v len) cursor := by
  intro i off
  unfold replace
  repeat' rw [write,ite_eq_right (by omega)]

theorem Nop.commute (layout : Layout sp out cursor) (r : RegMap) (st : Bytes) (v len : PAddr) :
    replace (spill r st sp) cursor v len = spill r (replace st cursor v len) sp := by
  have := layout.beforeCursor
  have := layout.low
  funext i
  by_cases h : sp ≤ i
  · unfold replace spill Node.Property.stack write
    simp only [ite_eq_right (by omega : ¬ (sp-64+24 ≤ i ∧ i < sp-64+24+8))]
    simp (disch := omega) only [ite_eq_right]
  · rw [away _ _ _ _ _ (Or.inl (by omega))]
    unfold spill Node.Property.stack write replace
    simp (disch := omega) only [write,ite_eq_right]

theorem Skipped.run (c : Context) (reader : Reader c.bank m pa dt)
    (layout : Layout sp out cursor) (args : Call r sp out cursor)
    (skip : Skipped dt j k) (slice : Slice st cursor pa dt j)
    (room : k+4 ≤ Fdt.word dt 36) (direct : Direct (token dt k)) (ret : PAddr) :
    ∃ n s, program.run c.bank (rv_pc% KA.fdtChild [32])
        (frame (testing r ret (address pa dt j) (Node.Property.available dt j) (token dt j))
          (spill r st sp) m) n =
      some ((rv_pc% KA.fdtChild [44]),frame (frontRegs r (address pa dt k)
        (Node.Property.available dt k) (token dt k)) (spill r s sp) m) ∧
        Slice s cursor pa dt k ∧ Away st s cursor := by
  induction skip generalizing ret st with
  | done =>
    exact ⟨5,st,afterTag c reader layout args (spillSlice layout slice r) room rfl direct ret,
      slice,fun _ _ => rfl⟩
  | @step i k tag rest ih =>
    have bound := rest.bounds room direct
    let v := address pa dt (i+4)
    let len := Node.Property.available dt (i+4)
    have step := Nop.step c reader layout args (spillSlice layout slice r) ret bound.1 rfl bound.2
    dsimp only at step
    rw [Nop.commute layout] at step
    obtain ⟨n,s,run,final,off⟩ := ih (Nop.replaced st cursor pa dt (i+4)) room direct (rv_pc% KA.fdtChild [30])
    rw [tag]
    exact ⟨_,s,Program.chain step run,final,fun p h => (off p h).trans (Nop.away st cursor v len p h)⟩

theorem front (c : Context) (reader : Reader c.bank m pa dt)
    (layout : Layout sp out cursor) (args : Call r sp out cursor)
    (slice : Slice st cursor pa dt j) (active : st (cursor+72) = 0)
    (skip : Skipped dt j k) (room : k+4 ≤ Fdt.word dt 36) (direct : Direct (token dt k)) :
    ∃ n s, program.run c.bank KA.fdtChild (frame r st m) n =
      some ((rv_pc% KA.fdtChild [44]),frame (frontRegs r (address pa dt k) (Node.Property.available dt k)
        (token dt k)) (spill r s sp) m) ∧ Slice s cursor pa dt k ∧ Away st s cursor := by
  have bound := skip.bounds room direct
  have left := beforeTag c reader layout args slice active bound.1 rfl bound.2
  obtain ⟨n,s,right,final,off⟩ := skip.run c reader layout args slice room direct (rv_pc% KA.fdtChild [16])
  exact ⟨_,s,Program.chain left right,final,off⟩

end M0.Runtime.Iterator
