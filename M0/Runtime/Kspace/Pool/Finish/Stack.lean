import M0.Code.Project
import M0.Runtime.Kspace.Pool.Finish.Spec
import M0.Runtime.Metadata.Steps

/-! The three register spills and the two-word callback range occupy
five distinct doublewords in a 48-byte frame. The first eight bytes
of the frame are untouched. -/
namespace M0.Runtime.Kspace.Pool.Finish.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {b : BootConfig} {s : State} {a sp ret : PAddr} {m : Memory}

def spills (r : RegMap) (sp : PAddr) := assignments (r.set 2 (frame sp)) slots
def payload (a sp : PAddr) : Stores :=
  [(frame sp + 8,a + Setup.direct),(frame sp + 16,a + Setup.direct + 4096)]
def writes (r : RegMap) (a sp : PAddr) := spills r sp ++ payload a sp

def pushed (s : State) (a sp : PAddr) : State :=
  ⟨((s.regs.set 2 (frame sp)).set 8 (Unused.cursor a)).set 10 15,
    install s.mem (spills s.regs sp)⟩
def loaded (s : State) (a sp : PAddr) := (pushed s a sp).set 9 Enlist.table

theorem Ready.slots (h : Ready b s a sp ret) : CanStore s.mem (writes s.regs a sp) :=
  StackStores.ready _ h.space h.layout.ready

theorem Ready.save (h : Ready b s a sp ret) : CanStore s.mem (spills s.regs sp) :=
  (CanStore.split (us := spills s.regs sp) (vs := payload a sp) h.slots).1

theorem Ready.args (h : Ready b s a sp ret) :
    CanStore (pushed s a sp).mem (payload a sp) :=
  (CanStore.split (us := spills s.regs sp) (vs := payload a sp) h.slots).2

theorem footprint (l : Layout sp) (s : State) (a : PAddr) :
    Writes s.mem (install s.mem (writes s.regs a sp)) (base sp) 40 :=
  StackStores.footprint _ _ _ _ l.bounds

theorem spillsEdit (l : Layout sp) (s : State) (a : PAddr) :
    Writes s.mem (pushed s a sp).mem (base sp) 40 :=
  StackStores.footprint _ (spills s.regs sp) _ _ (by
    have all := l.bounds
    simp only [places,List.all_cons,List.all_nil,Bool.and_eq_true] at all
    exact List.all_eq_true.mpr (by
      intro v hv
      change v ∈ [frame sp+40,frame sp+32,frame sp+24] at hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact all.1
      · exact all.2.1
      · exact all.2.2.1))

theorem pushRun (h : Ready b s a sp ret) :
    Early.run entry s push imageBank = some (tablePC,pushed s a sp) := by
  have valid : CanStore s.mem
      [(frame sp + 40,s.regs.get 1),(frame sp + 32,s.regs.get 8),(frame sp + 24,s.regs.get 9)] :=
    h.save
  apply Instruction.link (ops := rv_ops% push) (by kernel_rfl)
  erw [PadIntegral.adjust (frame sp) (by exact congrArg (· + (-48)) h.spAt),
    Segment.save valid,Segment.save valid.tail,Segment.save valid.tail.tail,
    PadIntegral.move (Unused.cursor a) (by exact h.cursor),PadIntegral.core 10 15]
  rfl

theorem before (l : Layout sp) (p : Plan b) (f : Slot.Frame b a) (j : Nat) (hj : j < 8) :
    (base sp).toNat + 40 ≤ (Slot.pa b a j).toNat :=
  Nat.le_trans l.below (Nat.le_trans (by decide +kernel) (f.afterDataAt p j hj))

theorem Dispatch.keep {q : PAddr} {len : Nat} {t : Memory}
    (h : Kspace.Pool.Finish.Dispatch m) (e : Writes m t q len)
    (d : apart q len (physical Enlist.table) 8)
    (c : apart q len (physical (Enlist.table + 32)) 8) :
    Kspace.Pool.Finish.Dispatch t :=
  ⟨e.keep h.destructor d,e.keep h.callback c⟩

theorem afterStack (l : Layout sp) {t : Memory}
    (h : Kspace.Pool.Finish.Dispatch m) (e : Writes m t (base sp) 40) :
    Kspace.Pool.Finish.Dispatch t :=
  Dispatch.keep h e (.inl (Nat.le_trans l.below (by decide +kernel)))
    (.inl (Nat.le_trans l.below (by decide +kernel)))

end M0.Runtime.Kspace.Pool.Finish.Drop
