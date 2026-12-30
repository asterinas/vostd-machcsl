import M0.Runtime.Kspace.Table.Boot.Linear.Child
import M0.Runtime.Kspace.Table.DirectMap.Down.Link
import M0.Runtime.Kspace.Table.DirectMap.Vacancy.Link

/-! A 4 KiB request must descend again. The new level-two page is
still a zero block, so its first slot follows the vacant arm and
reaches a second call to alloc_if_none. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {b : BootConfig} {s t u v z w : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def deeperRows := Down.compareRows ++ Vacancy.rows

theorem deeperIncluded {row} (hit : row ∈ deeperRows) : row ∈ requestRows := by
  rw [requestRows,Down.splitRows,List.append_assoc (code Down.init)]
  exact List.mem_append_left _ (List.mem_append_right _ hit)

theorem Attached.deeperReady (h : Attached img b s u t r a word) (p : Plan b)
    (cov : Descriptor.covered b) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (base : tailPage b = .base)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third) :
    Down.ReadyAt z (newPage b r a) cursorDepth .second (direct (offset (count b))) 0 := by
  have regs := (h.regs p entry small rest).after post
  refine ⟨regs.cursor,post.current,?_,regs.bias,regs.levelMax,(h.afterResume p entry small post).1,
    (h.inventory p cov entry small).child.frame.aligned,secondIndex (Cursor.Range.ofPlan p cov),
    by decide⟩
  rw [regs.tag,base]
  decide +kernel

structure Deeper (b : BootConfig) (z w : State) (child : PAddr) : Prop where
  regs : ResumeRegs b z
  gp : w.regs.get 3 = KA.cpuLocal
  space : Walk.StackSpace w.mem
  region : Memset.Region b.ram child 4096
  trace : ∃ v, Down.PostAt z v child cursorDepth .second 0 ∧
    Vacancy.Post v w entrySP (Check.guardAt (.large .second) cursorDepth) 0 0

theorem Deeper.fields (h : Deeper b z w child) :
    w.regs.get 2 = entrySP ∧ w.regs.get 10 = entrySP ∧
    w.regs.get 11 = Stack.addr cursorDepth + 327 ∧ w.regs.get 12 = Cursor.location ∧
    w.regs.get 1 = Vacancy.resumePC ∧
    PadIntegral.Read imageBank w.mem entrySP 8 (Check.guardAt (.large .second) cursorDepth + 8) ∧
    PadIntegral.Read imageBank w.mem (entrySP+8) 8 0 ∧
    PadIntegral.Read imageBank w.mem (entrySP+16) 8 (Table.Enter.ord 0) := by
  obtain ⟨_,down,call⟩ := h.trace
  exact ⟨call.stack,call.arg,call.token.trans ((down.keeps 18 (by decide)).trans h.regs.token),
    call.location.trans ((down.keeps 19 (by decide)).trans h.regs.location),call.ra,
    call.parent,call.pte,call.index⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image access p cov ram

theorem deeper (h : Attached img b s u t r a word) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (base : tailPage b = .base)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third) :
    ∃ w, Binary.path phys K cpu cfg Down.comparePC
      iprop(z.own cpu ∗ expandedPages b real r a word) deeperRows AllocEntry.entry
      iprop(w.own cpu ∗ expandedPages b real r a word) ∧ Deeper b z w (newPage b r a) := by
  obtain ⟨v,path,down⟩ := Down.runAt cpu hc image access (h.deeperReady p cov entry small rest base post)
  obtain ⟨_,_,sp,gp,_⟩ := h.fields
  have space : Walk.StackSpace v.mem := by
    rw [down.mem]
    exact (h.afterResume p entry small post).2
  have ready : Vacancy.Ready v (newPage b r a) entrySP (Check.guardAt (.large .second) cursorDepth) 0 :=
    ⟨(down.keeps 2 (by decide)).trans ((post.keeps 2 (by decide)).trans sp),
      down.address,down.guard,down.index,callRoom.frame,space,down.bound⟩
  obtain ⟨w,call,vacant⟩ := Vacancy.run (f := fun _ => 0) cpu hc image access ram ready
    h.childRegion (by rw [Table.Enter.selectedZero]; rfl)
  rw [Table.Enter.selectedZero] at vacant
  refine ⟨w,?_,(h.regs p entry small rest).after post,(vacant.keeps 3 (by decide)).trans
    ((down.keeps 3 (by decide)).trans ((post.keeps 3 (by decide)).trans gp)),
    fun ok => vacant.writes.has (space ok),h.childRegion,v,down,vacant⟩
  exact frameExpanded ((path.frame (block (newPage b r a) 4096 (fun _ => 0))).append call)

end M0.Runtime.Kspace.Table.Boot.Linear
