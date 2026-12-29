import M0.Runtime.Format.Records
import M0.Runtime.EarlyBootPost

/-! Package the call arguments and preserved memory at the end of early
boot. All observations concern the same frame reached by the AP copies. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early Metadata
open Node (frame)

set_option maxHeartbeats 4200000
set_option maxRecDepth 65536

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

theorem earlyBootPost {ap : Nat} {r : RegMap} {st : Bytes} {m : Memory}
    (geo : Geometry.Suitable i.config) (call : i.callWithConstants img ap)
    (copies : i.CopiesFrom k img ap)
    (run : program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k))
      (ap + suffixBlocks i.config) = some (KA.fmtWrite,frame r st m)) :
    EarlyBootPost i.config r st m ∧ ReadOnly img (frame r st m).mem ∧
      Kspace.Cache.Seed img (frame r st m).mem := by
  obtain ⟨ro,cells,cache⟩ := i.retained k geo call run
  obtain ⟨s,t,first,args,last,report,_⟩ := copies
  let p := i.plan geo
  have space : Allocation.Space i.config (i.tailStart k img (i.handoffFile k)).mem :=
    Allocation.spaceTail i img k (i.handoffFile k) _ _ (i.separatedStart k img p.end_le)
  have bound : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) (i.mappedOfSuitable geo)
  obtain ⟨pair,caller,flags⟩ := pairAtFormat p (i.linearBound p bound) (space.transport (Allocation.runShape first))
    args last
  obtain rfl := (Prod.mk.inj (Option.some.inj ((Replay.Program.chain first last).symm.trans run))).2
  have hit (a : PAddr) (h : (Span.mk initStackPA initStackSize (fun _ => 0)).covers a 8 = true) :
      (Span.mk initStackPA initStackSize st).covers a 8 = true := h
  have left := (Allocation.head_word (hit (Report.metaPA+0x68) (by decide +kernel))
    (m := m)).mp pair.1.1
  have right := (Allocation.head_word (hit (Report.metaPA+0x70) (by decide +kernel))
    (m := m)).mp pair.1.2
  have a : (Report.metaPA+0x68).toNat - initStackPA.toNat = 0x3e58 := by decide +kernel
  have b : (Report.metaPA+0x70).toNat - initStackPA.toNat = 0x3e60 := by decide +kernel
  simp only [Span.read,Span.offset,a,b] at left right
  have saved := (Allocation.head_word (hit (Report.metaPA-16) (by decide +kernel))
    (m := m)).mp pair.2
  have c : (Report.metaPA-16).toNat - initStackPA.toNat = 0x3de0 := by decide +kernel
  refine ⟨⟨report,space.transport (Allocation.runShape run),cells,⟨left,right⟩,?_,caller,flags⟩,ro,cache⟩
  simpa only [Span.read,Span.offset,c] using saved

end M0.Runtime.Input
