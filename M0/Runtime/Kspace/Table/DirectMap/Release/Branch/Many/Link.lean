import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Many.Proof

/-! Specialize the mixed traversal to a fully populated range
of child pointers. Every visited descriptor is unlocked on return. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

namespace Many
variable {allow : PAddr → Prop}
variable {b : BootConfig} {s t u v w z : State} {a child q : PAddr} {d i j n : Nat}
    {r : Slice} {f : Bytes} {m m' : Memory}

/-- One held level-one child per visited PTE. Different entries may
name the same table. The allowed set may also contain other locks. -/
def Children (b : BootConfig) (m : Memory) (r : Slice) (allow : PAddr → Prop) (f : Bytes) : Prop :=
  ∀ i, r.first ≤ i → i < r.stop → ∃ q, allow q ∧ Table.Enter.selected f i = Encode.encoded q 0 ∧
    Encode.Fits q ∧ Cursor.Lock.HeldAt b m q 1

theorem Children.pointer (h : Children b m r allow f) (lo : r.first ≤ i) (hi : i < r.stop) :
    Pointer b m allow f i := by
  obtain ⟨q,ok,slot,fits,held⟩ := h i lo hi
  obtain ⟨_,_,locked⟩ := held.locked
  exact ⟨q,ok,slot,fits,held.frame,held.level,Segment.narrow ⟨_,locked⟩ (by decide)⟩

theorem Complete.clearedChild (out : Complete b s z a d r allow f)
    (children : Children b s.mem r allow f) (i : Nat) (lo : r.first ≤ i) (hi : i < r.stop) :
    ∃ q, allow q ∧ Table.Enter.selected f i = Encode.encoded q 0 ∧
      Word z.mem (Unlock.flag b q) 1 0 := by
  rcases out.cleared i lo hi with leaf | ⟨q,ok,slot,_,word⟩
  · obtain ⟨q,_,slot,_⟩ := children i lo hi
    rw [slot] at leaf
    exact False.elim (leaf.2 (Encode.pointerFlags (child := q) rfl).2)
  exact ⟨q,ok,slot,word⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem runAll (ok : allow a) (enter : Enter.Ready b s a d r)
    (mapped : Memset.Region b.ram a 4096) (safe : Has s.mem (Unlock.flag b a) 1)
    (deep : 224 ≤ d) (children : Children b s.mem r allow f) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entryPC
      iprop(s.own cpu ∗ block a 4096 f) Branch.program (jumpPc (s.regs.get 1))
      iprop(z.own cpu ∗ block a 4096 f) ∧ Returned b s z a d allow ∧
      ∀ i, r.first ≤ i → i < r.stop → ∃ q, allow q ∧ Table.Enter.selected f i = Encode.encoded q 0 ∧
        Word z.mem (Unlock.flag b q) 1 0 := by
  have ready : Ready b s a d r allow f :=
    ⟨enter,ok,mapped,safe,deep,fun _ lo hi => .inr (children.pointer lo hi)⟩
  obtain ⟨z,path,out⟩ := runMixed (rsw := rsw) cpu hc image p cov ram ready
  exact ⟨z,path,out.toReturned,out.clearedChild children⟩

theorem run (ok : allow a) (enter : Enter.Ready b s a d r)
    (mapped : Memset.Region b.ram a 4096) (safe : Has s.mem (Unlock.flag b a) 1)
    (deep : 224 ≤ d) (children : Children b s.mem r allow f) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entryPC
      iprop(s.own cpu ∗ block a 4096 f) Branch.program (jumpPc (s.regs.get 1))
      iprop(z.own cpu ∗ block a 4096 f) ∧ Returned b s z a d allow := by
  obtain ⟨z,path,out,_⟩ := runAll (rsw := rsw) cpu hc image p cov ram ok enter mapped safe deep children
  exact ⟨z,path,out⟩

end Many
end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
