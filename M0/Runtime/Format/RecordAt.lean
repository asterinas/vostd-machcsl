import M0.Runtime.Format.Records
import M0.Runtime.Format.Nested

/-! At the recursive call the two words extracted from stack memory
are determined by the actual AP and metadata executions. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early Metadata
open Node (frame)

set_option maxHeartbeats 4200000
set_option maxRecDepth 65536

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

def recordAt (img : Image) (n : Nat) : Prop :=
  ∀ {r st m}, program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
    some (KA.fmtWrite,frame r st m) →
    read st 0x3e58 8 = message ∧ read st 0x3e60 8 = argArray

theorem recordOfCopies {ap : Nat} (geo : Geometry.Suitable i.config)
    (copies : i.CopiesFrom k img ap) :
    i.recordAt k img (ap + suffixBlocks i.config) := by
  obtain ⟨s,t,first,args,last,_,_⟩ := copies
  let p := i.plan geo
  have space : Allocation.Space i.config (i.tailStart k img (i.handoffFile k)).mem :=
    Allocation.spaceTail i img k (i.handoffFile k) _ _ (i.separatedStart k img p.capacity)
  have bound : pa.toNat + 40 ≤ 2^39 :=
    Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) (i.mappedOfSuitable geo)
  have pair := pairAtFormat p (i.linearBound p bound) (space.transport (Allocation.runShape first))
    args last
  intro r st m run
  obtain rfl := (Prod.mk.inj (Option.some.inj ((Replay.Program.chain first last).symm.trans run))).2
  have hit (a : PAddr) (h : (Span.mk initStackPA initStackSize (fun _ => 0)).covers a 8 = true) :
      (Span.mk initStackPA initStackSize st).covers a 8 = true := h
  have left := (Allocation.head_word (hit (Report.metaPA+0x68) (by decide +kernel))
    (m := m)).mp pair.1
  have right := (Allocation.head_word (hit (Report.metaPA+0x70) (by decide +kernel))
    (m := m)).mp pair.2
  have a : (Report.metaPA+0x68).toNat - initStackPA.toNat = 0x3e58 := by decide +kernel
  have b : (Report.metaPA+0x70).toNat - initStackPA.toNat = 0x3e60 := by decide +kernel
  simp only [Span.read,Span.offset,a,b] at left right
  exact ⟨left,right⟩

end M0.Runtime.Input
