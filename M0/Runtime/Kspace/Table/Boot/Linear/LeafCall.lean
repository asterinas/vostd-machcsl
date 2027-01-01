import M0.Runtime.Kspace.Table.Boot.Linear.Medium
import M0.Runtime.Kspace.Table.DirectMap.Replace.Link

/-! Recompute the slot in replace_cur_entry using the byte written by
the cursor descent. The second load uses the same fresh page as the
first. The entry passed to the callee is a concrete stack record. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {s t u v z w : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

abbrev SlotVisit (w y : State) (l : Page) (pa : PAddr) (i : Nat) :=
  Replace.Visit w y callDepth l (Stack.addr cursorDepth + 48) (direct pa) 0 i

abbrev SlotCall (b : BootConfig) (w v : State) (l : Page) :=
  SlotVisit w v l (offset (count b)) 0

abbrev LeafCall (b : BootConfig) (w v : State) := SlotCall b w v (.large .second)

variable {l : Page} {step : DirectMap.Resume.Step}

/-- Both the first slot after a descent and later slots on the same
page use this replacement call. -/
theorem replaceInput {va : PAddr} (call : SlotBranch v w)
    (guard : Check.Guard w.mem child cursorDepth l va)
    (level : PadIntegral.Read imageBank w.mem (Stack.addr cursorDepth + 48 + 104) 1 l.level)
    (space : Walk.StackSpace w.mem) (frame : Slot.Frame b child) :
    Replace.Input w child callDepth l (Stack.addr cursorDepth + 48) va := by
  refine ⟨⟨by constructor <;> decide +kernel,space,call.stack⟩,?_⟩
  intro src save
  have separated : apart (Replace.Prologue.base callDepth) 48
      (physical (Check.guardAt l cursorDepth)) 8 ∧
      apart (Replace.Prologue.base callDepth) 48 (physical (Check.guardAt l cursorDepth + 8)) 8 := by
    cases l with
    | base => decide +kernel
    | large d => cases d <;> decide +kernel
  refine ⟨save.cursor.trans call.second,(save.keeps 11 (by decide)).trans call.second,
    ⟨level.1,save.writes.keep level.2 (by decide +kernel)⟩,?_,frame.aligned⟩
  exact ⟨⟨guard.active.1,save.writes.keep guard.active.2 separated.1⟩,
    ⟨guard.descriptor.1,save.writes.keep guard.descriptor.2 separated.2⟩,
    ⟨guard.start.1,save.writes.keep guard.start.2 (by decide +kernel)⟩⟩

theorem CheckedSlot.input (h : CheckedSlot b z w child l)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va child 0) step)
    (matching : step.next.truncate 8 = l.level) (frame : Slot.Frame b child) :
    Replace.Input w child callDepth l (Stack.addr cursorDepth + 48)
      (direct (offset (count b))) := by
  obtain ⟨_,_,call⟩ := h.trace
  have level := post.level
  rw [← h.mem,matching] at level
  exact replaceInput call h.guard level h.space frame

theorem Medium.input (h : Medium b z w child)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va child 0) .third)
    (frame : Slot.Frame b child) :
    Replace.Input w child callDepth (.large .second) (Stack.addr cursorDepth + 48)
      (direct (offset (count b))) :=
  CheckedSlot.input h post rfl frame

theorem requestKeep {exec : Bool} {m m' : Memory} {page : Page} {pa q : PAddr} {k : Nat}
    (req : DirectMap.Enter.RequestFor m cursorDepth page pa exec) (edit : Writes m m' q k)
    (low : q.toNat + k ≤ (physical (Stack.addr cursorDepth + 208)).toNat) :
    DirectMap.Enter.RequestFor m' cursorDepth page pa exec := by
  have transfer {va : PAddr} {i : Nat} {v : BitVec (8 * i)}
      (cell : PadIntegral.Read imageBank m va i v)
      (atOrAbove : (physical (Stack.addr cursorDepth + 208)).toNat ≤ (physical va).toNat :=
        by decide +kernel) : PadIntegral.Read imageBank m' va i v :=
    ⟨cell.1,edit.keep cell.2 (.inl (Nat.le_trans low atOrAbove))⟩
  exact ⟨transfer req.present,transfer req.level,transfer req.flags,transfer req.kind,
    transfer req.address⟩

theorem requestAfterResume {page : Page} {pa : PAddr}
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va child 0) step)
    (req : DirectMap.Enter.RequestFor t.mem cursorDepth page pa) :
    DirectMap.Enter.RequestFor z.mem cursorDepth page pa := by
  obtain ⟨_,level,guard⟩ := post.writes
  exact requestKeep (requestKeep req level (by decide +kernel)) guard (by
    cases step <;> decide +kernel)

theorem leafRowsIncluded : Replace.rows ⊆ rows := by
  intro row hit
  simp only [rows,Install.rows,leafRows,List.mem_append,hit,true_or,or_true]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

omit p cov in
theorem CheckedSlot.replace (args : CheckedSlot b z w child l)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va child 0) step)
    (matching : step.next.truncate 8 = l.level) (frame : Slot.Frame b child)
    (index : Check.shiftedLevel l (direct (offset (count b))) &&& 511 = Table.Enter.ord 0) :
    ∃ v, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.replaceEntry
      iprop(w.own cpu ∗ block child 4096 (fun _ => 0)) Replace.rows KA.pteReplace
      iprop(v.own cpu ∗ block child 4096 (fun _ => 0)) ∧ SlotCall b w v l := by
  obtain ⟨v,path,out⟩ := Replace.atLevel cpu hc image (Tree.access cpu hc b rsw) ram
    (args.input post matching frame) args.region (fun _ => 0) index (by decide)
  rw [Table.Enter.selectedZero] at out
  exact ⟨v,path,out⟩

theorem toLeafCall (h : Attached img b s u t r a word) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third)
    (args : Medium b z w (newPage b r a)) :
    ∃ v, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.replaceEntry
      iprop(w.own cpu ∗ expandedPages b real r a word) Replace.rows KA.pteReplace
      iprop(v.own cpu ∗ expandedPages b real r a word) ∧ LeafCall b w v := by
  obtain ⟨v,path,out⟩ := CheckedSlot.replace (rsw := rsw) cpu hc image ram args post rfl
    (h.inventory p cov entry small).child.frame (secondIndex (Cursor.Range.ofPlan p cov))
  exact ⟨v,frameExpanded path,out⟩

end M0.Runtime.Kspace.Table.Boot.Linear
