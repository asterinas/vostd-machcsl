import M0.Runtime.Kspace.Table.Cursor.Dfs.Empty.Spec
import M0.Runtime.Kspace.Table.Cursor.Dfs.Read.Link
import M0.Runtime.Kspace.Table.Cursor.Dfs.Iterate

/-! Iterate over a zeroed table, then restore the DFS frame. The
restore lemma also applies after nested calls with a modified heap. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Empty
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Start (Slice)

variable {b : BootConfig} {s t : State} {a : PAddr} {i d : Nat} {r : Slice}


variable {u : State}

structure Stable (s t : State) : Prop where
  stack : t.regs.get 2 = s.regs.get 2
  gp : t.regs.get 3 = s.regs.get 3
  tp : t.regs.get 4 = s.regs.get 4
  mem : t.mem = s.mem

theorem stableRead (h : Stable s u) (read : Read.Post u t 0) : Stable s t :=
  ⟨(read.keeps 2 (by decide)).trans h.stack,(read.keeps 3 (by decide)).trans h.gp,
    (read.keeps 4 (by decide)).trans h.tp,read.mem.trans h.mem⟩

theorem stableStep (h : Stable s u) (step : Step.Post u t a r i) : Stable s t :=
  ⟨(step.keeps 2 (by decide)).trans h.stack,(step.keeps 3 (by decide)).trans h.gp,
    (step.keeps 4 (by decide)).trans h.tp,step.mem.trans h.mem⟩

theorem pop {l : BitVec 8} (h : Start.InputFrame b s a d l)
    (saved : Callee.Frame.Saved Start.bytes (Start.sp d) s.regs u.mem)
    (ptr : u.regs.get 2 = Start.sp d) :
    Early.run Start.returnPC u restore imageBank =
      some (exitPC s,⟨Callee.Frame.restored Start.bytes s.regs u.regs,u.mem⟩) := by
  have base : Start.sp d + Start.bytes.signExtend 64 = s.regs.get 2 := by
    rw [h.stack,show Start.bytes.signExtend 64 = BitVec.ofNat 64 128 by decide,
      Start.sp,Stack.plus,Nat.sub_add_cancel h.room.lower]
  exact Callee.Frame.restore (q := u.regs) (xs := restore) (pc := Start.returnPC)
    (by kernel_rfl) saved ptr base rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {K : IProp GF} {cfg : MConf} {bank : RamBank} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (ram : bank.Within machine.ram)
include hc image access

theorem finish {l : BitVec 8} (h : Start.InputFrame b s a d l)
    (saved : Callee.Frame.Saved Start.bytes (Start.sp d) s.regs u.mem)
    (ptr : u.regs.get 2 = Start.sp d) (gp : u.regs.get 3 = s.regs.get 3)
    (tp : u.regs.get 4 = s.regs.get 4) :
    ∃ t, Binary.path phys K cpu cfg Start.returnPC (u.own cpu)
      (code restore) (exitPC s) (t.own cpu) ∧ Post s u t := by
  refine ⟨_,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (pop h saved ptr),
    ⟨⟨Callee.Frame.restored_regs _ _ _,?_,?_⟩,rfl⟩⟩
  · exact gp
  · exact tp

include ram

theorem scan (ready : Step.Ready s a r r.first) (region : Memset.Region bank a 4096) :
    ∃ t, Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 (fun _ => 0))
      scanRows Start.returnPC iprop(t.own cpu ∗ block a 4096 (fun _ => 0)) ∧
      Step.Point t a r r.stop ∧ Stable s t := by
  refine Iterate.run cpu hc image access Read.rows (fun _ => block a 4096 (fun _ => 0))
    (fun _ => Stable s) ?_ (fun inv step => stableStep inv step)
    ready (Nat.le_refl _) ⟨rfl,rfl,rfl,rfl⟩
  intro j v _ pt inv
  obtain ⟨w,path,read⟩ := Read.empty cpu hc access ram (pt.read region)
  exact ⟨w,path,pt.afterRead read,stableRead inv read⟩

end M0.Runtime.Kspace.Table.Cursor.Dfs.Empty
