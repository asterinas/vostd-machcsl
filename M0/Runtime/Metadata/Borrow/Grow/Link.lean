import M0.Runtime.Metadata.Borrow.Grow.Proof
import M0.Runtime.Metadata.Borrow.Reserve.Link
import M0.Runtime.Metadata.Borrow.Allocate.Link
import MachCSL.Binary.Bind

/-! Run the same linked instruction sequence at any of the three
inlined Sv48 allocation sites. Only pages below the end of the direct
map are handed to memset. A stopped request retains its unmodified PTE. -/
namespace M0.Runtime.Metadata.Borrow.Grow
open MachCSL LeanRV64D M0.Early M0.Mapped Pools Allocation
open Iris Iris.BI Iris.ProofMode
open Reserve (Level)
open Captured (Live Supply FrameWrites)
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {s x y z t u : State}
    {i a pa : PAddr} {l : Level} {bank : RamBank}
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF}

theorem request (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (live : Live b c s i) (supply : Supply b c r) (l : Level) :
    Binary.path phys K cpu cfg (Reserve.request l) (s.own cpu)
      (startRows l) (Allocate.dest c)
      iprop(∃ y : State, ⌜Request s y c l⌝ ∗ y.own cpu) := by
  have first := Reserve.valid cpu hc image access live.reserve l
  unfold Binary.Contract.Valid at first
  dsimp only [Reserve.contract] at first
  unfold startRows
  refine first.bind ?_
  intro x lock
  have alloc := Allocate.valid cpu hc image access (live.choose supply lock)
    (lock.fields live.fields) (live.afterReserve lock) l
  unfold Binary.Contract.Valid at alloc
  dsimp only [Allocate.contract] at alloc
  apply alloc.consequence .rfl
  iintro ⟨%y,%selected,Hy⟩
  iexists y
  iframe Hy
  ipureintro
  exact ⟨x,lock,selected⟩

private theorem finish (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (ram : b.ram.Within machine.ram)
    (target : bank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (h : Ready b c r s i bank pa) (selected : child c = some a)
    (request : Request s y c l) (real : BootImage) :
    Binary.path phys K cpu cfg (Allocate.dest c) iprop(y.own cpu ∗ rest real pa r none)
      (finishRows l) (Descend.exitPC l)
      iprop(∃ u : State, ⌜Post b c r i l s u⌝ ∗ u.own cpu ∗ rest real pa r (some a)) := by
  obtain ⟨x,lock,alloc⟩ := request
  obtain ⟨hit,mapped⟩ := child_eq.mp selected
  have even : jumpPc (Commit.returnPC l) = Commit.returnPC l := by cases l <;> decide +kernel
  have clear := h.supply.finish cpu hc ram access p hit mapped (alloc.memset hit) even real
  have entry : Allocate.dest c = Blocks.fillStart := by simp [Allocate.dest,Commit.dest,hit,Commit.memsetPC]
  rw [entry]
  unfold Binary.Contract.Valid at clear
  dsimp only [Captured.finishContract] at clear
  simp only [finishRows,rest,spare,Tree.material,Tree.slot]
  intro img ok
  rw [Binary.codeOK_append,Bool.and_eq_true,Binary.codeOK_append,Bool.and_eq_true] at ok
  specialize clear img ok.1
  unfold Binary.resumeAt at clear ⊢
  iintro ⟨Hw,Hc,Hclk,Hp,HK,⟨Hy,Hslot,Hpool⟩,HΦ⟩
  icases windows_append img Memset.rows (Install.rowsAt l ++ Descend.rowsAt l) $$ Hw with ⟨Hzero,Hw⟩
  icases windows_append img (Install.rowsAt l) (Descend.rowsAt l) $$ Hw with ⟨Hencode,Hload⟩
  iapply clear
  iframe Hzero Hc Hclk Hp HK Hy Hpool
  iintro Hc Hclk Hp HK ⟨%z,%filled,Hz,Hpage,Hpool⟩
  have ready := h.live.install h.access h.addr lock alloc hit filled.post filled.page
  have store := Install.valid cpu hc image target access ready l img ok.2.1
  dsimp only [Install.contract] at store
  unfold Binary.resumeAt at store
  iapply store
  iframe Hencode Hc Hclk Hp HK Hz Hslot
  iintro Hc Hclk Hp HK ⟨%t,%stored,Ht,Hupdated⟩
  have down := h.live.descend p lock alloc hit filled.post filled.page stored
  have load := Descend.fromBlock cpu hc ram access down img ok.2.2
  unfold Binary.resumeAt at load
  iapply load
  iframe Hload Hc Hclk Hp HK Ht Hpage
  iintro Hc Hclk Hp HK ⟨%u,%read,Hu,Hwords⟩
  iapply HΦ $$ Hc Hclk Hp HK
  iexists u
  iframe Hu Hupdated Hwords Hpool
  ipureintro
  exact Post.installed p h.live selected lock alloc filled stored read

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (ram : b.ram.Within machine.ram)
    (target : bank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (h : Ready b c r s i bank pa) (l : Level) (real : BootImage) :
    (contract (GF := GF) cpu b c r s i pa l real).Valid phys K cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract,rows]
  refine (request cpu hc image access h.live h.supply l).bindFrame (rest real pa r none) ?_
  intro y received
  cases selected : child c with
  | some a =>
    simp only [dest,selected,Option.isSome_some,ite_true]
    exact finish cpu hc image ram target access p h selected received real
  | none =>
    simp only [dest,selected,Option.isSome_none,Bool.false_eq_true,ite_false]
    intro img _
    unfold Binary.resumeAt
    iintro ⟨_,Hc,Hclk,Hp,Hk,Hy,HΦ⟩
    iapply HΦ $$ Hc Hclk Hp Hk
    iexists y
    iframe Hy
    ipureintro
    exact Post.stopped selected received

end M0.Runtime.Metadata.Borrow.Grow
