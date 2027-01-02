import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Transfer
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Inherit

/-! One successful allocation followed by the guard transfer. The same
proof handles a newly locked parent and a guard from the preceding level.
The second stage inherits the fresh level-two guard without relocking. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {owner : PAddr}
variable {b : BootConfig} {s t u : State} {a fresh word old root source lo hi : PAddr}
    {img : Image} {i d : Nat} {xs : List PAddr} {l : BitVec 8} {rank order : PAddr}
    {pool : FreeRAM} {real : BootImage}

def stageRows := rows ++ transferRows
def secondRows := (inheritRows ++ rows) ++ transferRows

theorem stopAtOne (order lo hi : PAddr) :
    Cursor.Child.Advance.descend 1 order lo hi = false :=
  decide_eq_false (fun bad => (by decide +kernel : (1 : PAddr) ≠ 2) bad.1)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem stage (elf : Kspace.Next.ImageOK img) (initial : Inputs img b owner t a fresh old word xs)
    (request : Request b t u a l rank d source hi i)
    (range : Interval t order lo hi) (ranks : rank = 1 ∨ rank = 2)
    (deep : 384 ≤ d) (one : Cached.Fresh b root pool fresh) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocatePC
      iprop(u.own cpu ∗ block a 4096 (fun _ => 0) ∗ real.pool pool.free)
      stageRows (Cursor.Child.Advance.target (Cursor.Child.Advance.descend rank order lo hi))
      iprop(∃ z : State, ⌜Survey img b owner t z a fresh (old-4096) word (l-1) order d source lo hi xs
        (Cursor.Child.Advance.descend rank order lo hi)⌝ ∗ z.own cpu ∗
        block fresh 4096 (fun _ => 0) ∗ block a 4096 (installed i fresh) ∗
        real.pool (pool.takeRange fresh 4096).free) := by
  have take := valid (rsw := rsw) (real := real) cpu hc image p cov ram elf initial request deep one
  unfold Binary.Contract.Valid at take
  dsimp only [contract] at take
  apply take.bind (own := fun y : State => iprop(y.own cpu ∗ block a 4096 (installed i fresh) ∗
    block fresh 4096 (fun _ => 0) ∗ real.pool (pool.takeRange fresh 4096).free))
  intro y returned
  have away : a ∉ xs := fun hit => initial.away (List.mem_append_left _ hit)
  have path := transfer (rsw := rsw) cpu hc image p cov ram returned range
    request.layout ranks away initial.distinct initial.region
  apply (path.frame iprop(block a 4096 (installed i fresh) ∗
    real.pool (pool.takeRange fresh 4096).free)).consequence
  · iintro ⟨Hy,Hchild,Hlast,Hp⟩
    iframe Hy Hlast Hchild Hp
  iintro ⟨⟨%z,%done,Hz,Hlast⟩,Hchild,Hp⟩
  iexists z
  iframe Hz Hlast Hchild Hp
  ipureintro
  exact done

theorem inheritedStage {parent : PAddr} {pending : List PAddr}
    (elf : Kspace.Next.ImageOK img) (initial : Inputs img b owner t a fresh old word xs)
    (first : Survey img b owner s t parent a old word 2 order d source lo hi pending true)
    (layout : Cursor.New.Layout d) (deep : 384 ≤ d) (one : Cached.Fresh b root pool fresh) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Child.savePC
      iprop(t.own cpu ∗ block a 4096 (fun _ => 0) ∗ real.pool pool.free)
      secondRows Cursor.Lock.savePC
      iprop(∃ z : State, ⌜Survey img b owner t z a fresh (old-4096) word 1 order d source lo hi xs false⌝ ∗
        z.own cpu ∗ block fresh 4096 (fun _ => 0) ∗
        block a 4096 (installed (Cursor.Child.slotAt 21 lo) fresh) ∗
        real.pool (pool.takeRange fresh 4096).free) := by
  obtain ⟨u,call,request⟩ := inherited first layout (rsw := rsw)
    cpu hc image p cov ram deep (by decide) initial.parent
  have path := stage (real := real) (rsw := rsw) cpu hc image p cov ram elf initial request
    first.interval (.inl rfl) deep one
  rw [stopAtOne] at path
  have start : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Child.savePC
      iprop(t.own cpu ∗ block a 4096 (fun _ => 0) ∗ real.pool pool.free)
      inheritRows AllocEntry.allocatePC
      iprop(u.own cpu ∗ block a 4096 (fun _ => 0) ∗ real.pool pool.free) := by
    apply (call.frame (real.pool pool.free)).consequence
    · iintro ⟨Ht,Hnode,Hpool⟩
      iframe Ht Hnode Hpool
    iintro ⟨⟨Hu,Hnode⟩,Hpool⟩
    iframe Hu Hnode Hpool
  rw [secondRows,List.append_assoc]
  exact start.append path

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
