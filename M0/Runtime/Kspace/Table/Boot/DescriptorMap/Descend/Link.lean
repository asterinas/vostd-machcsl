import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend.Initial
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend.Next

/-! Start at the selected physical node, and return the exact
destination and inventory determined by the two observed levels.
Each branch page contains the encoded pointer at its virtual slot. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DirectMap
open Cursor.New
open Cursor.Dfs.Start (Depth)
open Report (Word)
open PadIntegral (Read)
open DirectMap.Resume (Step)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child parent : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i d : Nat}
    {g : Pack.Guard} {inv : Cached.Inventory} {l : Depth} {step : Step}
    {m n : Memory}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem valid (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (region : Backed b) (h : Walk.Below img b s t z v r a x word parent l) :
    (contract (GF := GF) cpu real img b t v r a word parent l).Valid
      phys (Tree.token cpu b rsw) cpu cfg := by
  have distinct : (width b).tag ≠ (livePage b).tag := by
    rw [h.current]
    exact BitVec.ne_of_lt h.less
  obtain ⟨step,rfl,choice⟩ := route h.current h.less
  have start := initial h.entered small h.current
  have alloc := publish (rsw := rsw) (real := real) cpu hc image p cov ram elf (start.call p h.found)
  have first : (firstAim b).index step = vpn b := by rw [vpn,h.current]; rfl
  rw [first,show (firstAim b).page = width b by rfl] at alloc
  unfold Binary.Contract.Valid
  dsimp only [contract]
  rcases choice with ⟨same,short⟩ | ⟨rfl,base,long⟩
  · rw [leafPC same] at alloc
    apply Binary.path.consequence
      (Replay.Program.embedTransition alloc (List.subset_append_left ..)) .rfl
    simp only [tables,branchPages,destination,balance,ite_eq_right distinct,short,
      Bool.false_eq_true,ite_false]
    iintro ⟨%u,%done,Hu,Hparent,Hpage,Hpool⟩
    iexists u
    iframe Hu Hpage Hpool Hparent
    ipureintro
    exact done.1.destination p small region same
      (by simp [destination,distinct,short]) (by simp [balance,distinct,short])
      (by simp [short]) (fun _ => done.2.count)
  rw [againPC base] at alloc
  unfold rows
  apply alloc.bind (own := fun u : State => iprop(u.own cpu ∗
    block (node b r a parent) 4096 (Attach.page (inventory b r a) (vpn b)) ∗
    block (Attach.fresh (inventory b r a)) 4096 (fun _ => 0) ∗
    real.pool (Attach.spent (inventory b r a)).pool.free))
  intro u done
  have follow := secondStep (rsw := rsw) (real := real) cpu hc image p cov ram elf done.1 base
  apply (follow.frame (block (node b r a parent) 4096
    (Attach.page (inventory b r a) (vpn b)))).consequence
  · iintro ⟨Hu,Hparent,Hpage,Hpool⟩
    iframe Hu Hpage Hpool Hparent
  simp only [tables,branchPages,destination,balance,ite_eq_right distinct,long,ite_true]
  rw [show index b .second = slot (.large .second) (descriptorStart b) by rfl]
  iintro ⟨⟨%w,%last,Hw,Hmiddle,Hpage,Hpool⟩,Hparent⟩
  iexists w
  iframe Hw Hpage Hpool Hparent Hmiddle
  ipureintro
  exact last.destination p small region base
    (by simp [destination,distinct,long]) (by simp [balance,distinct,long]) (fun _ => ⟨rfl,rfl⟩) (by simp [long])

theorem run (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (region : Backed b) (h : Walk.Below img b s t z v r a x word parent l) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocatePC
      iprop((Attach.tested v (node b r a parent) l).own cpu ∗
        block (node b r a parent) 4096 (fun _ => 0) ∗ real.pool (inventory b r a).pool.free)
      rows Check.entry
      iprop(∃ u : State, ⌜Destination img b t u r a word parent⌝ ∗
        u.own cpu ∗ tables b real r a parent (fun _ => 0)) :=
  valid (rsw := rsw) (real := real) cpu hc image p cov ram elf small region h

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Descend
