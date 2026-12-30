import M0.Runtime.Kspace.Table.Enter.Spec
import M0.Runtime.Kspace.Table.Clear.Proof

/-! Address reconstruction and one direct-map load. The root may already
contain entries. The borrowed page is returned with the same byte function. -/
namespace M0.Runtime.Kspace.Table.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s : State} {bank : RamBank} {a sp : PAddr} {i : Nat}

theorem address (aligned : a.toNat % 4096 = 0) (i : Nat) :
    ((Slot.va a 0 >>> 6) <<< 12) + (Clear.delta + offset i) = wordAt (direct a) i := by
  rw [← BitVec.add_assoc,Clear.address aligned]
  rfl

def locate (s : State) (a : PAddr) (i : Nat) : State :=
  let q := (s.set 10 (Slot.va a 0)).set 10 (Slot.va a 0 >>> 6)
  let q := (q.set 10 ((Slot.va a 0 >>> 6) <<< 12)).set 11 (Clear.delta + offset i)
  q.set 10 (wordAt (direct a) i)

theorem lookupRun (h : Live s a sp i) (aligned : a.toNat % 4096 = 0) :
    Early.run loopPC s lookup imageBank = some (loadPC,locate s a i) := by
  have delta : s.regs.get 18 + s.regs.get 21 = Clear.delta + offset i := by rw [h.delta,h.shift]
  apply Instruction.link (ops := rv_ops% lookup) (by kernel_rfl)
  erw [Segment.deref h.frame (by exact h.stack),Segment.shr (Slot.va a 0 >>> 6),
    Segment.shl ((Slot.va a 0 >>> 6) <<< 12),Segment.add (Clear.delta + offset i) (by exact delta),
    Segment.add (wordAt (direct a) i) (by exact address aligned i)]
  rfl

theorem selectedZero (i : Nat) : selected (fun _ => 0) i = 0 := by
  apply read_word
  intro j _
  simp [nthByte]

theorem loaded (region : Memset.Region bank a 4096) (hi : i < 512)
    (m : Memory) (f : Bytes) :
    PadIntegral.Read bank (⟨a,4096,f⟩ :: m) (wordAt (direct a) i) 8 (selected f i) := by
  obtain ⟨pa,ok⟩ := region.legal hi
  refine ⟨ok,?_⟩
  rw [pa]
  apply (head_word (region.cover f hi)).mpr
  simp only [Span.read,Span.offset,region.cell (Nat.le_of_lt hi),Nat.add_sub_cancel_left,selected]

theorem readRun (region : Memset.Region bank a 4096) (hi : i < 512)
    (s : State) (f : Bytes) :
    Early.run loadPC (Memset.lend (locate s a i) a 4096 f) readPte bank =
      some (savePC,Memset.lend ((locate s a i).set 10 (selected f i)) a 4096 f) := by
  apply Instruction.link (ops := rv_ops% readPte) (by kernel_rfl)
  unfold Memset.lend
  erw [Segment.deref (loaded region hi s.mem f)]
  rfl

/-- Lend one contiguous range to a checked load or store. Only the
temporary span is removed when returning the original memory list. -/
theorem lendPath [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {pc pf : PAddr} {sites : List Site}
    {n : Nat} {f g : Bytes} {t : State} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (access : Mapped.Access cpu cfg K) (covered : bank.Within machine.ram)
    (trace : Early.run pc (Memset.lend s a n f) sites bank = some (pf,Memset.lend t a n g)) :
    Binary.path phys K cpu cfg pc iprop(s.own cpu ∗ block a n f) (code sites) pf
      iprop(t.own cpu ∗ block a n g) := by
  have path := Early.run_pathWith covered cpu cfg hc access _ _ _ _ _ trace
  apply path.consequence
  all_goals
    unfold Memset.lend State.own
    simp only [owns,Span.own]
  · iintro ⟨⟨Hr,Hm⟩,Hpage⟩
    iframe Hr Hpage Hm
  iintro ⟨Hr,Hpage,Hm⟩
  iframe Hr Hpage Hm

theorem readPath [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (access : Mapped.Access cpu cfg K) (covered : bank.Within machine.ram)
    (region : Memset.Region bank a 4096) (hi : i < 512) (s : State) (f : Bytes) :
    Binary.path phys K cpu cfg loadPC iprop((locate s a i).own cpu ∗ block a 4096 f)
      (code readPte) savePC iprop(((locate s a i).set 10 (selected f i)).own cpu ∗ block a 4096 f) :=
  lendPath cpu hc access covered (readRun region hi s f)

end M0.Runtime.Kspace.Table.Enter
