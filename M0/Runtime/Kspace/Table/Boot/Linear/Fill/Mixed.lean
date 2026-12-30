import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Spec
import M0.Runtime.Kspace.Table.DirectMap.Down.Proof

/-! A suffix shorter than another 2 MiB page requests a 4 KiB leaf.
Check the active guard and load the first empty PTE from the same page,
then pass the actual index to alloc_if_none. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

def downRows := ((DirectMap.Enter.rows ++ Down.rows) ++ Vacancy.rows)

structure Lower (img : Image) (b : BootConfig) (s w : State) (r : FreeRAM)
    (a word : PAddr) : Prop extends Live img b w.mem r a word (slots b) where
  page : tailPage b = .large .second
  gp : w.regs.get 3 = KA.cpuLocal
  space : Walk.StackSpace w.mem
  trace : ∃ z v, DirectMap.Enter.PostFor s z cursorDepth b.limit (pos b (slots b)) .base
      (tailPage b) .third ∧ Down.PostAt (Down.initial z cursorDepth) v (tailFrame b r a)
      cursorDepth .second (slots b) ∧
      Vacancy.Post v w entrySP (Check.guardAt (.large .second) cursorDepth) (slots b) 0

theorem Lower.indirect (h : Lower img b s w r a word) :
    AllocEntry.Indirect b w (newPage b r a) callDepth entrySP secondRef 0 2 := by
  obtain ⟨_,_,_,_,entry⟩ := h.trace
  have enough : 2^21 ≤ b.limit.toNat % 2^30 := by
    have page := h.page
    unfold tailPage at page
    split at page
    · assumption
    contradiction
  have level := h.state.level
  have frame := h.state.frame
  rw [tailFrame,ite_eq_left enough] at frame level
  rw [h.page] at level
  have desc := h.cursor.middle.descriptor
  have spills := callRoom.writes w
  exact ⟨entry.stack,entry.arg,callRoom,h.space,frame,level,
    ⟨entry.parent.1,spills.keep entry.parent.2 (by decide +kernel)⟩,
    ⟨desc.1,spills.keep desc.2 (by decide +kernel)⟩,
    ⟨entry.pte.1,spills.keep entry.pte.2 (by decide +kernel)⟩⟩

theorem Lower.fields (h : Lower img b s w r a word) :
    w.regs.get 1 = Vacancy.resumePC ∧ w.regs.get 11 = Stack.addr cursorDepth + 327 ∧
    w.regs.get 12 = Cursor.location ∧
    PadIntegral.Read imageBank w.mem (entrySP+16) 8 (Table.Enter.ord (slots b)) := by
  obtain ⟨_,_,_,down,entry⟩ := h.trace
  exact ⟨entry.ra,entry.token.trans (down.keeps 18 (by decide)),
    entry.location.trans (down.keeps 19 (by decide)),entry.index⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem lower (h : Ready img b s r a word (slots b))
    (ne : left b (slots b) ≠ 0) :
    ∃ w : State, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (stop b)
      iprop(s.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b)))
      downRows AllocEntry.entry
      iprop(w.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b))) ∧
      Lower img b s w r a word := by
  have base := Cursor.Range.ofPlan p cov
  have access := Tree.access cpu hc b rsw
  obtain ⟨page,sel⟩ := (endFacts base).2 ne
  obtain ⟨z,beginPath,out⟩ := DirectMap.Enter.runFor cpu hc image access
    (h.enter base (Nat.le_refl _) ne sel (by decide +kernel))
  rw [page,show DirectMap.Enter.targetFor (.large .second) .base = Down.entry by kernel_rfl] at beginPath
  have live := h.toLive.below p out.writes (by decide +kernel)
  have init := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (Down.initRunFor out.cursor live.cursor.token live.cursor.location)
  have guard := live.cursor.guard
  have idx := index base (Nat.le_refl (slots b))
  have current := out.current
  rw [page] at guard idx current
  have ready : Down.ReadyAt (Down.initial z cursorDepth) (tailFrame b r a) cursorDepth .second
      (direct (pos b (slots b))) (slots b) :=
    ⟨out.cursor,current,by change z.regs.get 21 ≤ _; rw [out.tag]; decide +kernel,
      out.bias,rfl,guard,live.state.frame.aligned,idx,bound b⟩
  obtain ⟨v,walk,down⟩ := Down.runAt cpu hc image access ready
  have space : Walk.StackSpace v.mem := by rw [down.mem]; exact out.space
  have load : Vacancy.Ready v (tailFrame b r a) entrySP (Check.guardAt (.large .second) cursorDepth)
      (slots b) := ⟨(down.keeps 2 (by decide)).trans out.stack,down.address,down.guard,
        down.index,callRoom.frame,space,down.bound⟩
  have empty : Table.Enter.selected (table b word (slots b)) (slots b) = 0 := by
    rw [slot,ite_eq_right (Nat.lt_irrefl _)]
  obtain ⟨w,call,vacant⟩ := Vacancy.run (f := table b word (slots b)) cpu hc image access ram
    load live.cursor.region (by rw [empty]; rfl)
  rw [empty] at vacant
  have same : v.mem = z.mem := down.mem
  rw [← same] at live
  rw [stop,Loop.targetPC,ite_eq_right ne,downRows,Down.splitRows]
  exact ⟨w,((beginPath.append (init.append walk)).frame _).append call,
    live.below p vacant.writes (by decide +kernel),page,
    (vacant.keeps 3 (by decide)).trans ((down.keeps 3 (by decide)).trans
      ((out.keeps 3 (by decide)).trans h.gp)),fun ok => vacant.writes.has (space ok),
    z,v,out,down,vacant⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
