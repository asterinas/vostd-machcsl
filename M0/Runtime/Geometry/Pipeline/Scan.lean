import M0.Code.Advance
import M0.Runtime.Geometry.Pipeline.Proof
import M0.Runtime.Geometry.Buffers

/-! Run the data-dependent normalization loop on the caller's full memory.
The number and order of emitted records come from the search proof.
The stack scratch areas are framed out of the saved caller state. -/

namespace M0.Runtime.Geometry.Pipeline
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Normalize M0.FrameMeta

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

open M0.Regions M0.Runtime.View
open private M0.Runtime.Geometry.Normalize.backing M0.Runtime.Geometry.Normalize.output
  from M0.Runtime.Geometry.MergeRoute

variable {rs : List Region} {top : Nat} {b : BootConfig} {s u : State}

/-- Start immediately after the source records have been aligned. -/
structure Aligned (rs : List Region) (top : Nat) (s : State) : Prop where
  sep : View.separated s.mem
  registers : Buffers.Regs s.regs (word (rs.length * 24))
  limit : s.regs.get 18 = word top
  gp : bootGP s.regs
  records : ∃ ds, hasSpan s.mem (Geometry.Normalize.input ds) ∧ Search.Rows ds 0 rs
  ra : Report.Word s.mem (phys bound + 0x40) 8 (rv_next% entry [370])

private theorem live (h : Aligned rs top s) (f : Buffers.Initialized s u) :
    liveRegs rs.length u.regs (word top) = u.regs := by
  have e8 : u.regs.get 8 = Collect.output := (f.kept 8 (by decide)).trans h.registers.output
  have e9 : u.regs.get 9 = destination := (f.kept 9 (by decide)).trans h.registers.dst
  have e18 : u.regs.get 18 = word top := (f.kept 18 (by decide)).trans h.limit
  have e19 : u.regs.get 19 = 0x3000 := f.kept 19 (by decide)
  have e20 : u.regs.get 20 = word (rs.length * 24) := (f.kept 20 (by decide)).trans h.registers.bytes
  have e21 : u.regs.get 21 = 0 := (f.kept 21 (by decide)).trans h.registers.zero
  have e22 : u.regs.get 22 = tmp := f.kept 22 (by decide)
  apply Reserved.update_eq
  simp only [Reserved.known,List.all_cons,List.all_nil,Bool.and_eq_true,checkWord_eq,
    bne_iff_ne,f.stack,e8,e9,e18,e19,e20,e21,e22,and_true]
  decide +kernel

private theorem liftRun {x y : State} {bank : RamBank} {pc pf : PAddr} {sites : List Site}
    (rel : simulation.holds x s) (exec : Early.run pc x sites bank = some (pf,y)) :
    ∃ t, Early.run pc s sites bank = some (pf,t) ∧ simulation.holds y t ∧
      Frame x.mem s.mem t.mem ∧ t.mem.map area = s.mem.map area := by
  let F := framed simulation x.mem s.mem
  let R : Simulation := {
    rel := fun a m => F.rel a m ∧ m.map area = s.mem.map area
    access := by
      rintro a a' m b n v w ⟨h,sh⟩ run
      obtain ⟨t,out,q⟩ := F.access h run
      exact ⟨t,out,q,(View.shape out).trans sh⟩
  }
  have start : R.holds x s := ⟨rel.1,⟨rel.2,rfl,fun _ h => h⟩,rfl⟩
  obtain ⟨t,run,eq,⟨sim,_,keep⟩,shape⟩ := R.block bank pc sites start exec
  exact ⟨t,run,⟨eq,sim⟩,keep,shape⟩

structure Scanned (rs : List Region) (top : Nat) (m : Memory) (t : State) : Prop where
  ready : Merge.ready t.regs
  gp : bootGP t.regs
  table : ∃ xs, hasSpan t.mem (scratch xs) ∧ encodes xs (Search.result rs top)
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Geometry.Normalize.Stable a n → Report.Word t.mem a n v

theorem Input.scan (h : Input rs top) (v : (layoutFor b).Valid)
    (a : Aligned rs top s) (lo : View.available s.mem Buffers.deep) (f : Buffers.Initialized s u) :
    ∃ t, Early.run afterCopy u (Search.sites rs top) b.ram = some (Copy.entry,t) ∧
      Scanned rs top u.mem t := by
  have sep : View.separated u.mem := by unfold View.separated; rw [f.shape]; exact a.sep
  have space : View.available u.mem ⟨(phys tmp).toNat,0x3008⟩ := by
    unfold View.available; rw [f.shape]
    exact Buffers.inside lo (by unfold Interval.inside; decide +kernel)
  obtain ⟨xs,hx⟩ := View.take (base := phys tmp) space
  obtain ⟨ds,hd,rows⟩ := a.records
  have small : View.separated (Merge.work xs ds) := by
    change Geometry.Normalize.footprint.Pairwise Interval.apart
    decide +kernel
  have sub : Submem (Merge.work xs ds) u.mem := by
    intro q hq
    simp only [Merge.work,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact hx
    exact f.source hd
  obtain ⟨q,out,exec,check,hm,gp,enc⟩ :=
    Search.run u.regs xs rows h.count h.fits h.positive h.endpt h.room
  rw [live a f] at exec
  have exec' := View.sites_bank (M0.Runtime.Geometry.Normalize.backing v xs ds) exec
  obtain ⟨t,run,⟨eq,rel⟩,keep,shape⟩ :=
    liftRun (x := ⟨u.regs,Merge.work xs ds⟩) (s := u) ⟨rfl,relate small sep sub⟩ exec'
  rw [hm] at rel
  refine ⟨t,run,?_,?_,⟨out,M0.Runtime.Geometry.Normalize.output rel List.mem_cons_self,enc⟩,shape,?_⟩
  · rw [← eq]
    simp only [Merge.check,Merge.ready,Bool.and_eq_true,checkWord_eq,_root_.and_assoc] at check ⊢
    exact check
  · rw [← eq]
    exact gp.trans ((f.kept 3 (by decide)).trans a.gp)
  intro _ _ _ old free
  exact keep free old

end M0.Runtime.Geometry.Pipeline
