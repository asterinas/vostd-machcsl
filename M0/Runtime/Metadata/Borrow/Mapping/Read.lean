import M0.Runtime.Metadata.Borrow.Mapping.Miss
import M0.Runtime.Metadata.Borrow.Tree.Read
import M0.Runtime.Metadata.Borrow.Follow.Link
import M0.Runtime.Metadata.Borrow.Next.Link

/-! Reuse an installed child. Return the borrowed doubleword to the
same tree before following the machine branch, with the exact word
read and both cursor positions intact. -/
namespace M0.Runtime.Metadata.Borrow.Mapping
open MachCSL LeanRV64D M0.Early M0.Mapped Pools Allocation
open Iris Iris.BI Iris.ProofMode
open Reserve (Level)
open Captured (Live Supply FrameWrites)
set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

open Captured (target)
variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {s u t : State}
    {i a pa pc exit word : PAddr} {l : Level} {bank : RamBank}
    {tree : Tree.Model} {n : Nat} {goal : Cursors → Goal}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} {cpu : CPU} {real : BootImage}

omit [BootWindow] in
theorem readCell {pf : PAddr} {post : State → Prop} {part : Switch.Code} {cell : IProp GF}
    (step : Binary.path phys K cpu cfg pc iprop(s.own cpu ∗ cell)
      part pf iprop(∃ t : State, ⌜post t⌝ ∗ t.own cpu ∗ cell))
    (subset : part ⊆ rows) (same : ∀ {t}, post t → t.mem = s.mem)
    (view : Tree.own tree ⊢ cell ∗ (cell -∗ Tree.own tree))
    (cont : ∀ t, post t → path cpu cfg K real b pf t tree r c n exit goal) :
    path cpu cfg K real b pc s tree r c n exit goal := by
  unfold path
  intro img ok
  have start := Replay.Program.embedTransition step (fun _ h => subset h) img ok
  unfold Binary.resumeAt at start ⊢
  unfold resources
  iintro ⟨#Hw,Hc,Hclk,Hp,Hk,⟨Hs,Htree,Hfree⟩,HΦ⟩
  icases view $$ Htree with ⟨Hcell,Hclose⟩
  iapply start
  iframe Hw Hc Hclk Hp Hk Hs Hcell
  iintro Hc Hclk Hp Hk ⟨%t,%facts,Ht,Hcell⟩
  have resume := cont t facts
  unfold path at resume
  have saved : FrameWrites s.mem t.mem := by rw [same facts]; exact .refl _
  have run := resume.consequence .rfl (earlierResult saved)
  specialize run img ok
  unfold Binary.resumeAt resources at run
  iapply run
  iframe Hw Hc Hclk Hp Hk Ht Hfree HΦ
  iapply Hclose $$ Hcell

theorem follow {pte : PAddr} (hc : Config (GF := GF) cfg)
    (ram : b.ram.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (page : Page b a) (h : Live b c s i) (input : s.regs.get 10 = Encode.encoded a 0)
    (l : Level)
    (view : let cell := bytesPointsTo (GF := GF) (Descend.address a (target b i) l) 8 (DFrac.own 1) pte
            Tree.own tree ⊢ cell ∗ (cell -∗ Tree.own tree))
    (cont : ∀ u, Follow.Post s u a l pte → Live b c u i →
      legal (u.regs.get (Descend.destReg l)) 8 b.ram = true →
      physical (u.regs.get (Descend.destReg l)) = Descend.address a (target b i) l →
      path cpu cfg K real b (Follow.dest l pte) u tree r c n exit goal) :
    path cpu cfg K real b (Follow.entry l) s tree r c n exit goal := by
  have step := Follow.valid cpu hc ram access (Follow.ready p page l h input) pte
  unfold Binary.Contract.Valid at step
  dsimp only [Follow.contract,Segment.Cell.contract] at step
  rw [h.target] at step
  refine readCell step (followRows l) (fun e => e.mem) view ?_
  intro u post
  obtain ⟨ok,addr⟩ := Follow.postAccess p page post
  rw [h.target] at addr
  exact cont u post (Follow.live h post) ok addr

end M0.Runtime.Metadata.Borrow.Mapping
