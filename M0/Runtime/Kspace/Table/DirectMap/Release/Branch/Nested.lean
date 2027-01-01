import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Unwind
import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Many.Link

/-! A single recursive slot followed by zero or more leaves. The
callee gets its own frame of page resources and returns them intact. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

variable {allow : PAddr → Prop}
variable {b : BootConfig} {s t u v w : State} {a child : PAddr} {d i : Nat} {r : Slice} {f : Bytes}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem descend (P : IProp GF) (ok : allow a)
    (h : Enter.Ready b s a d r) (region : Memset.Region b.ram a 4096)
    (flag : Has s.mem (Unlock.flag b a) 1) (last : r.stop = i+1)
    (slot : Table.Enter.selected f i = Encode.encoded child 0) (fits : Encode.Fits child)
    (leaves : ∀ j, r.first ≤ j → j < i → Scan.Leaf (Table.Enter.selected f j))
    (recur : ∀ t, Call b s t a child d r i →
      ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entryPC
        iprop(t.own cpu ∗ P) program (jumpPc (t.regs.get 1)) iprop(u.own cpu ∗ P) ∧
        Returned b t u child (d-112) allow) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entryPC
      iprop((s.own cpu ∗ block a 4096 f) ∗ P) program (jumpPc (s.regs.get 1))
      iprop((z.own cpu ∗ block a 4096 f) ∗ P) ∧ Returned b s z a d allow := by
  obtain ⟨t,path,out⟩ := follow (rsw := rsw) cpu hc image p cov ram h region last slot fits
  obtain ⟨u,inside,ret⟩ := recur t out
  rw [out.returnPC] at inside
  obtain ⟨z,up,done⟩ := unwind (rsw := rsw) cpu hc image p cov ram ok h region flag last out ret leaves
  have framed : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entryPC
      iprop((t.own cpu ∗ block a 4096 f) ∗ P) program stepPC
      iprop((u.own cpu ∗ block a 4096 f) ∗ P) := by
    apply (inside.frame (block a 4096 f)).consequence
    · iintro ⟨⟨Hs,Hf⟩,Hp⟩
      iframe Hs Hp Hf
    iintro ⟨⟨Hs,Hp⟩,Hf⟩
    iframe Hs Hf Hp
  refine ⟨z,Replay.Program.embedTransition (((path.frame P).append framed).append (up.frame P)) ?_,done⟩
  intro row hit
  simp only [program,List.mem_append] at hit ⊢
  grind only

theorem withBase (ok : allow a) (inside : allow child)
    (h : Enter.Ready b s a d r) (region : Memset.Region b.ram a 4096)
    (flag : Has s.mem (Unlock.flag b a) 1) (last : r.stop = i+1)
    (slot : Table.Enter.selected f i = Encode.encoded child 0) (fits : Encode.Fits child)
    (leaves : ∀ j, r.first ≤ j → j < i → Scan.Leaf (Table.Enter.selected f j))
    (frame : Slot.Frame b child) (level : Report.Word s.mem (Slot.pa b child 0 + 3) 1 1)
    (locked : Has s.mem (Unlock.flag b child) 1) (depth : 224 ≤ d) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entryPC
      iprop(s.own cpu ∗ block a 4096 f) program (jumpPc (s.regs.get 1))
      iprop(z.own cpu ∗ block a 4096 f) ∧ Returned b s z a d allow := by
  have ready : Many.Ready b s a d r allow f := by
    refine ⟨h,ok,region,flag,depth,?_⟩
    intro j lo hi
    by_cases eq : j = i
    · subst j; exact .inr ⟨child,inside,slot,fits,frame,level,locked⟩
    exact .inl (leaves j lo (by omega))
  obtain ⟨z,path,out⟩ := Many.runMixed (rsw := rsw) cpu hc image p cov ram ready
  exact ⟨z,path,out.toReturned⟩

end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
