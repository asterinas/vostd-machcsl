import M0.Runtime.Kspace.Table.Boot.Linear.Child
import M0.Runtime.Kspace.Table.DirectMap.Check.Link
import M0.Runtime.Kspace.Table.DirectMap.Branch.Link

/-! A sufficiently long partial GiB requests a 2 MiB leaf. Load the
first PTE from the new level-two page and follow the empty branch to
the actual replacement call. Return the unmodified page to the caller. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
open DirectMap

variable {b : BootConfig} {s t u v : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

variable {z w : State}

def mediumRows := Check.rows ++ Branch.rows

theorem mediumIncluded : mediumRows ⊆ rows := by
  intro i hi
  apply List.mem_append_left
  simp only [mediumRows,List.mem_append] at hi
  simp only [inspectRows,List.mem_append]
  exact hi.elim (fun h => .inl (.inr h)) .inr

abbrev SlotBranch (pre w : State) :=
  Branch.PostAt pre w false (DirectMap.Enter.sp cursorDepth) (Stack.addr cursorDepth + 48)
    (Stack.addr cursorDepth + 208)

structure CheckedSlot (b : BootConfig) (z w : State) (child : PAddr) (l : Page) : Prop where
  regs : ResumeRegs b z
  gp : w.regs.get 3 = KA.cpuLocal
  space : Walk.StackSpace w.mem
  region : Memset.Region b.ram child 4096
  guard : Check.Guard w.mem child cursorDepth l (direct (offset (count b)))
  trace : ∃ v, Check.Checked z v l 0 false ∧ SlotBranch v w

abbrev Medium (b : BootConfig) (z w : State) (child : PAddr) :=
  CheckedSlot b z w child (.large .second)

theorem CheckedSlot.mem {child : PAddr} {l : Page} (h : CheckedSlot b z w child l) :
    w.mem = z.mem := by
  obtain ⟨_,check,call⟩ := h.trace
  exact call.mem.trans check.mem

theorem Medium.mem {child : PAddr} (h : Medium b z w child) : w.mem = z.mem :=
  CheckedSlot.mem h

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image access p cov ram

omit p cov in
theorem inspectVacant {child va : PAddr} {l : Page} {i : Nat}
    (ready : Check.ReadyFor z l cursorDepth)
    (sp : z.regs.get 2 = DirectMap.Enter.sp cursorDepth)
    (arg : z.regs.get 9 = Stack.addr cursorDepth + 208)
    (guard : Check.Guard z.mem child cursorDepth l va)
    (frame : Slot.Frame b child) (region : Memset.Region b.ram child 4096)
    (index : Check.shiftedLevel l va &&& 511 = Table.Enter.ord i) (hi : i < 512)
    (f : Bytes) (empty : Table.Enter.selected f i = 0) :
    ∃ w, Binary.path phys K cpu cfg Check.entry iprop(z.own cpu ∗ block child 4096 f)
      mediumRows KA.replaceEntry iprop(w.own cpu ∗ block child 4096 f) ∧
      ∃ v, Check.Checked z v l i false ∧ SlotBranch v w := by
  obtain ⟨v,read,check⟩ := Check.atLevel (present := false) cpu hc image access ram ready
    guard frame region f index hi (by rw [empty]; rfl)
  have args : Branch.Ready v (DirectMap.Enter.sp cursorDepth)
      (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth + 208) :=
    ⟨(check.keeps 2 (by decide)).trans sp,(check.keeps 8 (by decide)).trans ready.cursor,
      (check.keeps 9 (by decide)).trans arg⟩
  obtain ⟨w,path,call⟩ := Branch.runAt cpu hc image access false args
  exact ⟨w,read.append (path.frame _),v,check,call⟩

omit p cov in
/-- Inspect slot zero of a freshly cleared table, preserving its bytes
while setting up the replacement call for the chosen leaf level. -/
theorem mediumAt {child : PAddr} {l : Page} (regs : ResumeRegs b z)
    (page : tailPage b = l) (sp : z.regs.get 2 = entrySP) (gp : z.regs.get 3 = KA.cpuLocal)
    (guard : Check.Guard z.mem child cursorDepth l (direct (offset (count b))))
    (space : Walk.StackSpace z.mem) (frame : Slot.Frame b child)
    (region : Memset.Region b.ram child 4096)
    (index : Check.shiftedLevel l (direct (offset (count b))) &&& 511 = Table.Enter.ord 0) :
    ∃ w, Binary.path phys K cpu cfg Check.entry
      iprop(z.own cpu ∗ block child 4096 (fun _ => 0)) mediumRows KA.replaceEntry
      iprop(w.own cpu ∗ block child 4096 (fun _ => 0)) ∧ CheckedSlot b z w child l := by
  have ready : Check.ReadyFor z l cursorDepth :=
    ⟨regs.cursor,by rw [regs.tag,page],by rw [regs.factor,page],regs.bias⟩
  obtain ⟨w,path,v,check,call⟩ := inspectVacant cpu hc image access ram ready sp regs.arg
    guard frame region index (by decide) (fun _ => 0) (Table.Enter.selectedZero _)
  have same := call.mem.trans check.mem
  exact ⟨w,path,regs,call.gp.trans ((check.keeps 3 (by decide)).trans gp),
    by rw [same]; exact space,region,by rw [same]; exact guard,v,check,call⟩

theorem medium (h : Attached img b s u t r a word) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (large : tailPage b = .large .second)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third) :
    ∃ w, Binary.path phys K cpu cfg Check.entry
      iprop(z.own cpu ∗ expandedPages b real r a word) mediumRows KA.replaceEntry
      iprop(w.own cpu ∗ expandedPages b real r a word) ∧ Medium b z w (newPage b r a) := by
  obtain ⟨guard,space⟩ := h.afterResume p entry small post
  have regs := (h.regs p entry small rest).after post
  obtain ⟨_,_,sp,gp,_⟩ := h.fields
  obtain ⟨w,path,done⟩ := mediumAt cpu hc image access ram regs large
    ((post.keeps 2 (by decide)).trans sp) ((post.keeps 3 (by decide)).trans gp)
    guard space (h.inventory p cov entry small).child.frame h.childRegion
    (secondIndex (Cursor.Range.ofPlan p cov))
  exact ⟨w,frameExpanded path,done⟩

end M0.Runtime.Kspace.Table.Boot.Linear
