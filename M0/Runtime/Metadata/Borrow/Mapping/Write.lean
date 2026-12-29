import M0.Runtime.Metadata.Borrow.Mapping.Layer
import M0.Runtime.Metadata.Borrow.Tree.Encoding
import M0.Runtime.Metadata.Borrow.Leaf.Link

/-! One descriptor PTE update. The continuation gets the exact contents
for the whole mapped prefix, together with the live allocator cursors
and the state needed to execute the back edge. -/
namespace M0.Runtime.Metadata.Borrow.Mapping
open MachCSL LeanRV64D M0.Early M0.Mapped Pools Allocation
open Iris Iris.BI Iris.ProofMode
open Reserve (Level)
open Captured (Live Supply FrameWrites)
set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

open Captured (target)

structure Iteration (b : BootConfig) (i word : PAddr) (tree : Tree.Model) : Prop where
  bound : i < Descriptor.pages b
  before : Tree.Uniform b i.toNat tree (Tree.contents b word)

structure Stored (b : BootConfig) (i word : PAddr) (c : Cursors) (r : FreeRAM)
    (tree : Tree.Model) (u : State) : Prop where
  mapped : Tree.Uniform b (i.toNat+1) tree (Tree.contents b word)
  supply : Supply b c r
  policy : Policy u word
  state : ∃ s, Live b c s i ∧ Leaf.Post s u (Captured.pagePA b i) (Descriptor.pages b)

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {s u t : State}
    {i a pa pc exit word : PAddr} {l : Level} {bank : RamBank}
    {tree : Tree.Model} {n : Nat} {goal : Cursors → Goal}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} {cpu : CPU} {real : BootImage}

def Later (cpu : CPU) (cfg : MConf) (K : IProp GF) (real : BootImage)
    (b : BootConfig) (i word : PAddr) (n : Nat) (exit : PAddr) (goal : Cursors → Goal) :=
  ∀ {c r tree u}, Stored b i word c r tree u →
    path cpu cfg K real b (Leaf.dest i (Descriptor.pages b)) u tree r c n exit goal

theorem write {upper : Tree.Top} {mid : Tree.Middle} {leaf : Tree.Leaf}
    (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (ram : b.ram.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (coverage : Descriptor.covered b)
    (it : Iteration b i word tree) (h : Live b c s i) (supply : Supply b c r)
    (policy : Policy s word) (route : Tree.Trail tree (target b i) upper mid leaf)
    (top : Page b upper.page) (middle : Page b mid.page) (bottom : Page b leaf.page)
    (legalVA : legal (s.regs.get 8) 8 b.ram = true)
    (addr : physical (s.regs.get 8) = Descend.address leaf.page (target b i) .last)
    (cont : Later cpu cfg K real b i word n exit goal) :
    path cpu cfg K real b Leaf.entry s (Tree.putLeaf upper mid (target b i) (some leaf))
      r c n exit goal := by
  have slot := Tree.writeAfter (GF := GF) upper mid leaf (target b i)
  rw [it.before.freshSlot p coverage it.bound route] at slot
  have page := Captured.descriptorPage p coverage it.bound
  have ready := Leaf.afterDescend h legalVA addr page policy.armed policy.isa
  have step := Leaf.valid cpu hc image ram access ready
  unfold Binary.Contract.Valid at step
  dsimp only [Leaf.contract] at step
  rw [h.index] at step
  unfold path
  intro img ok
  have run := Replay.Program.embedTransition step (fun _ m => leafRows m) img ok
  unfold Binary.resumeAt at run ⊢
  unfold resources
  iintro ⟨#Hw,Hc,Hclk,Hp,Hk,⟨Hs,Htree,Hfree⟩,HΦ⟩
  icases slot $$ Htree with ⟨Hpte,Hclose⟩
  iapply run
  iframe Hw Hc Hclk Hp Hk Hs Hpte
  iintro Hc Hclk Hp Hk ⟨%u,%post,Hu,Hp'⟩
  let value := Tree.contents b word i.toNat
  let out := Tree.putValue upper mid leaf (target b i) value
  have saved : Stored b i word c r out u :=
    ⟨it.before.advance p coverage it.bound route top middle bottom,
      supply,policy.keep post.preserved,s,h,post⟩
  have carry := cont saved
  unfold path at carry
  have after := carry.consequence .rfl (earlierResult post.preserved)
  specialize after img ok
  unfold Binary.resumeAt resources at after
  iapply after
  iframe Hw Hc Hclk Hp Hk Hu Hfree HΦ
  unfold out value Tree.contents Captured.pagePA
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  iapply Hclose $$ %(Leaf.encoded (Index.delta i + (selectedCursor b).tail) word) Hp'

end M0.Runtime.Metadata.Borrow.Mapping
