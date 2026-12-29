import M0.Runtime.Allocation.CountState
import M0.DeviceTree.Node.Descriptor

/-! The selected RAM regions, logger writes and register saves cannot
alter the FDT descriptor or any part of the DTB beyond the kernel. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize M0.Runtime.Report M0.Runtime.Geometry
open M0.Rust.PostFdt

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Preserved (m t : Memory) : Prop where
  shape : t.map View.area = m.map View.area
  keep : ∀ {a n v}, Word m a n v → Selection.Stable a n → Log.Away a n →
    base.toNat + 104 ≤ a.toNat → Word t a n v

variable {b : BootConfig} {m t : Memory} {s : State}

theorem Preserved.descriptor {pa : PAddr} {dt : File} (post : Preserved m t)
    (h : Node.Descriptor m pa dt) : Node.Descriptor t pa dt := by
  obtain ⟨base,size,start,strings,bytes,len⟩ := h
  refine ⟨post.keep base ?_ ?_ ?_,post.keep size ?_ ?_ ?_,post.keep start ?_ ?_ ?_,
    post.keep strings ?_ ?_ ?_,post.keep bytes ?_ ?_ ?_,post.keep len ?_ ?_ ?_⟩
  all_goals decide +kernel

theorem Preserved.high {a n v} (post : Preserved m t) (h : Word m a n v)
    (lo : Input.Tail.apPA.toNat ≤ a.toNat) : Word t a n v := by
  apply post.keep h
  · have less : ∀ x ∈ Selection.footprint, x.start + x.len ≤ Input.Tail.apPA.toNat := by
      decide +kernel
    exact fun x hx => Or.inl (Nat.le_trans (less x hx) lo)
  · refine ⟨Or.inl (Nat.le_trans ?_ lo),Or.inl (Nat.le_trans ?_ lo),
      Or.inl (Nat.le_trans ?_ lo),Or.inl (Nat.le_trans ?_ lo),Or.inl (Nat.le_trans ?_ lo),
      Or.inl (Nat.le_trans ?_ lo),Or.inl (Nat.le_trans ?_ lo)⟩
    all_goals decide +kernel
  exact Nat.le_trans (by decide +kernel) lo

theorem fromSelectionKeep {allowHigh : Bool} (p : Plan b allowHigh) (prefer : Prefer (layoutFor b))
    (h : Selection.BeforeLog b s) :
    ∃ out, program.run b.ram Allocator.callPC s (Selection.toCpus b) = some (KA.cpus,out) ∧
      AtCpus b out ∧ Preserved s.mem out.mem := by
  obtain ⟨out,run,final⟩ := fromSelection p prefer h
  obtain ⟨u,left,mid⟩ := Selection.publish h.source p.layout prefer h.sp h.gp
  obtain ⟨v,mem⟩ := h.max
  have input : Log.Input u.mem :=
    ⟨mid.early,mid.keep h.sample (by decide +kernel),mid.keep h.state (by decide +kernel),
      ⟨v,mid.keep mem (by decide +kernel)⟩,mid.keep h.cmd (by decide +kernel)⟩
  obtain ⟨q,right,hs,_,_,space,_⟩ := Log.execute p (h.source.space.transport mid.shape) input u.regs mid.sp
  have tree := Log.keep u.regs (mid.keep h.tree (by decide +kernel)) (by decide +kernel)
  obtain ⟨t,last,w,_⟩ := start p space (hs.trans mid.sp) tree
  have all := transfer left (transfer right last)
  unfold Selection.toCpus at run
  rw [← Nat.add_assoc, run] at all
  obtain rfl := (Prod.mk.inj (Option.some.inj all)).2
  refine ⟨_,run,final,runShape run,?_⟩
  intro a n z hz stable away high
  exact w.keep (Log.keep u.regs (mid.keep hz stable) away) (Or.inl high)

end M0.Runtime.Allocation.Processors
