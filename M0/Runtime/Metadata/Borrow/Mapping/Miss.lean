import M0.Runtime.Metadata.Borrow.Mapping.Write
import M0.Runtime.Metadata.Borrow.Captured.Initial
import M0.Runtime.Metadata.Borrow.Resume.Spec

/-! An absent pointer leads to a fresh suffix of the walk. The
intermediate trees remain owned even when a later allocation fails. -/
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

variable {upper : Tree.Top} {mid : Tree.Middle}

theorem lastMiss (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (ram : b.ram.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (coverage : Descriptor.covered b) (it : Iteration b i word tree)
    (h : Grow.Ready b c r s i b.ram (Descend.address mid.page (target b i) .middle))
    (policy : Policy s word) (top : Tree.Acquire Tree.empty tree upper)
    (middle : Tree.Acquire Tree.empty (upper.get (Tree.index3 (target b i))) mid)
    (p3 : Page b upper.page) (p2 : Page b mid.page)
    (miss : mid.get (Tree.index2 (target b i)) = none)
    (cont : Later cpu cfg K real b i word n exit goal) :
    path cpu cfg K real b (Reserve.request .last) s
      (Tree.putMiddle upper (target b i) (some mid)) r c (n+1) exit goal := by
  refine grow hc image ram ram access p h .last
    (fun x => Tree.putLeaf upper mid (target b i) (x.map Tree.blank))
    (Tree.growLastAfter upper mid (target b i) miss) ?_
  intro page u _ advanced writes
  have leaf : Tree.Acquire Tree.blank (mid.get (Tree.index2 (target b i))) (Tree.blank page) :=
    miss.symm ▸ .fresh page
  exact write hc image ram access p coverage it advanced.live advanced.supply
    (policy.keep writes) ⟨top,middle,leaf⟩ p3 p2 advanced.page advanced.access advanced.addr cont

theorem middleMiss (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (ram : b.ram.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (coverage : Descriptor.covered b) (it : Iteration b i word tree)
    (h : Grow.Ready b c r s i b.ram (Descend.address upper.page (target b i) .root))
    (policy : Policy s word) (top : Tree.Acquire Tree.empty tree upper)
    (p3 : Page b upper.page) (miss : upper.get (Tree.index3 (target b i)) = none)
    (cont : Later cpu cfg K real b i word n exit goal) :
    path cpu cfg K real b (Reserve.request .middle) s (some upper) r c (n+2) exit goal := by
  refine grow hc image ram ram access p h .middle
    (fun x => Tree.putMiddle upper (target b i) (x.map Tree.empty)) (Tree.growMiddle miss) ?_
  intro page u _ advanced writes
  have middle : Tree.Acquire Tree.empty (upper.get (Tree.index3 (target b i))) (Tree.empty page) :=
    miss.symm ▸ .fresh page
  exact lastMiss hc image ram access p coverage it (advanced.ready rfl)
    (policy.keep writes) top middle p3 advanced.page rfl cont

omit [Board] [BootWindow] [CurCtx] in
theorem initial (p : Plan b) (coverage : Descriptor.covered b) (args : Captured.Args b s)
    (post : Resume.Post b s t) (supply : Supply b (Cursors.afterMetadata b) r) :
    Grow.Ready b (Cursors.afterMetadata b) r t 0 imageBank Lookup.rootPA := by
  obtain ⟨x,y,z,captured,setup,index,lookup⟩ := post
  have slot := Lookup.afterIndex p coverage args.sp args.base args.positive captured setup index
  exact ⟨Live.initial args captured setup index lookup,supply,
    by rw [lookup.cursor]; exact slot.access,by rw [lookup.cursor]; exact slot.addr⟩

theorem first (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (ram : b.ram.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (coverage : Descriptor.covered b) (args : Captured.Args b s)
    (post : Resume.Post b s t) (supply : Supply b (Cursors.afterMetadata b) r)
    (policy : Policy t word) (cont : Later cpu cfg K real b 0 word n exit goal) :
    path cpu cfg K real b Lookup.missPC t none r (Cursors.afterMetadata b) (n+3) exit goal := by
  have ready := initial p coverage args post supply
  have it : Iteration b 0 word none := ⟨(Tree.loopBound p.valid).mpr (FrameMeta.countBounds p.valid).1,.initial ..⟩
  refine grow hc image ram image access p ready .root (fun x => x.map Tree.empty)
    (Tree.emptyTree.1.trans Tree.rootOpen) ?_
  intro page u _ advanced writes
  exact middleMiss hc image ram access p coverage it (advanced.ready rfl)
    (policy.keep writes) (.fresh page) advanced.page rfl cont

end M0.Runtime.Metadata.Borrow.Mapping
