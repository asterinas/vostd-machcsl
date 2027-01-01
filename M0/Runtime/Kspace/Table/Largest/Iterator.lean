import M0.Runtime.Kspace.Table.Largest.Checks

/-! The three output words are produced consecutively. The individual
assertion stores all target the lower half of the callee frame. -/
namespace M0.Runtime.Kspace.Table.Largest
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s t u v : State} {pa va n : PAddr} {d o : Nat}

def written (s : State) (o : Nat) (pa va n : PAddr) : State :=
  ⟨s.regs,install s.mem (output o pa va n)⟩

theorem frame (h : Layout d o) (s : State) (va n : PAddr) :
    Writes s.mem (tested s d va n).mem (physical (sp d)) 16 := by
  have gap : (physical (sp d + 8)).toNat = (physical (sp d)).toNat + 8 := by
    have first := h.localSlot.2
    have after := h.returnSlot.2
    unfold ret at after
    unfold scratch at first
    omega
  have a : Writes s.mem (saved s d) (physical (sp d + 8)) 8 := Writes.store _ _ _ _
  have b (m : Memory) : Writes m (clear m d) (physical (sp d)) 16 :=
    (Writes.store m (physical (sp d)) 8 0).widen (Nat.le_refl _) (by omega)
  exact (((a.widen (by omega) (by omega)).trans (b _)).trans (b _)).trans (b _)

theorem savedRA (h : Ready s d o pa va n) :
    Word (tested s d va n).mem (ret d) 8 (s.regs.get 1) := by
  have ptr := h.layout.localSlot.2
  have slot := h.layout.returnSlot
  have gap : apart (scratch d) 8 (ret d) 8 := .inl (by rw [slot.2,ptr]; omega)
  have old : Word (saved s d) (ret d) 8 (s.regs.get 1) := same (h.space slot.1.2) _
  have w (m : Memory) : Writes m (clear m d) (scratch d) 8 := Writes.store _ _ _ _
  exact (w _).keep ((w _).keep ((w _).keep old gap) gap) gap

theorem storeable (h : Ready s d o pa va n) :
    CanStore (tested s d va n).mem (output o pa va n) :=
  StackStores.ready _ (fun ok => (frame h.layout s va n).has (h.space ok)) h.layout.resultArea.ready

theorem writeRun (h : Ready s d o pa va n) :
    Early.run writePC (tested s d va n) stores imageBank =
      some (restorePC,written (tested s d va n) o pa va n) := by
  have w := storeable h
  unfold output at w
  obtain ⟨a,ha⟩ := w _ List.mem_cons_self
  obtain ⟨b,hb⟩ := w.tail _ List.mem_cons_self
  obtain ⟨c,hc⟩ := w.tail.tail _ List.mem_cons_self
  apply Instruction.link (ops := rv_ops% stores) (by kernel_rfl)
  erw [Segment.store (op := .sd) a ha n (by exact congrArg (· + 0) h.result) (by exact h.size),
    Segment.store (op := .sd) b hb va (by exact congrArg (· + 8) h.result) (by exact h.first),
    Segment.store (op := .sd) c hc pa (by exact congrArg (· + 16) h.result) (by exact h.start)]
  rfl

theorem iterator (h : Ready s d o pa va n) :
    Iterator (written (tested s d va n) o pa va n).mem o pa va n := by
  have w := storeable h
  have sep : ((output o pa va n).map Prod.fst).Pairwise Borrow.disjoint := h.layout.resultArea.apart
  have first : Read imageBank (install (tested s d va n).mem (output o pa va n))
      (Stack.addr o + 0) 8 n := StackStores.read w sep 0 _ _
  rw [show Stack.addr o + 0 = Stack.addr o from BitVec.add_zero _] at first
  exact ⟨first,StackStores.read w sep 1 _ _,StackStores.read w sep 2 _ _⟩

end M0.Runtime.Kspace.Table.Largest
