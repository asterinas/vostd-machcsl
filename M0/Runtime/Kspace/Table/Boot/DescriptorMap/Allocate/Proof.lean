import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Return
import M0.Runtime.Kspace.Table.Cached.Proof
import M0.Runtime.Kspace.Table.Cursor.Live

/-! The instruction proof only needs one fresh frame from the caller.
A second allocation can use the same contract with the residual pool. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear
open Cursor.Child (arg refPtr)
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {owner : PAddr}
variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {x : BitVec 32} {l : BitVec 8} {rank : PAddr} {i d : Nat} {xs : List PAddr}

theorem claimedHeader [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {m : Memory} (p : Plan b) (child : ClaimedChild b m fresh l) :
    owns (GF := GF) m ⊢ ⌜Cursor.Lock.HeldAt b m fresh (l-1) ∧ Word m (Slot.pa b fresh 0) 2 0⌝ := by
  have clear : ∀ l : BitVec 8, (AllocEntry.Claimed.data l).extractLsb' 0 16 = 0 := by decide +kernel
  have count := Table.Lock.half (GF := GF) child.data
  rw [clear] at count
  iintro Hm
  ihave %fields := Cursor.headerBytes p child.frame child.data $$ Hm
  ihave %zero := count $$ Hm
  ipureintro
  exact ⟨⟨child.frame,fields.1,fields.2,child.locked⟩,zero⟩

variable {real : BootImage} {pool : FreeRAM} {root : PAddr}
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

variable {sp ref : PAddr} {n : BitVec 16}

/-- A successful cache hit publishes a child in the specified slot.
All other bytes of the parent page are preserved. -/
theorem callback (elf : Kspace.Next.ImageOK img)
    (h : Invocation img b owner c a fresh old word l n d sp ref i xs)
    (one : Cached.Fresh b root pool fresh)
    (dest : PAddr) (ra : jumpPc (c.regs.get 1) = dest) (f : Bytes) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocatePC
      iprop((AllocEntry.tested c d a l 0 sp ref).own cpu ∗ block a 4096 f ∗ real.pool pool.free)
      rows dest
      iprop(∃ z : State, ⌜Completion img b owner c z a fresh old word l n d sp ref xs⌝ ∗
        z.own cpu ∗ block a 4096 (AllocEntry.Install.updated f i (Encode.encoded fresh 0)) ∗
        block fresh 4096 (fun _ => 0) ∗ real.pool (pool.takeRange fresh 4096).free) := by
  let parent := block (GF := GF) a 4096 f
  let g := fun j => real.byte (fresh.toNat + j)
  let remain := real.pool (GF := GF) (pool.takeRange fresh 4096).free
  have take := one.take (GF := GF) ram real
  have split : iprop(parent ∗ real.pool pool.free) ⊢ block fresh 4096 g ∗ parent ∗ remain := by
    unfold g remain
    iintro ⟨Hparent,Hpool⟩
    icases take $$ Hpool with ⟨Hchild,Hpool⟩
    iframe Hchild Hparent Hpool
  have start := claim (rsw := rsw) cpu hc image p cov ram elf h g split
  unfold rows
  apply start.bind (own := fun t : State =>
    iprop(t.own cpu ∗ block fresh 4096 (fun _ => 0) ∗ parent ∗ remain))
  intro t prepared
  obtain ⟨z,path,out⟩ := publish (rsw := rsw) cpu hc image p cov ram h prepared dest ra f
  apply (path.frame iprop(block fresh 4096 (fun _ => 0) ∗ remain)).consequence
  · unfold parent
    iintro ⟨Ht,Hchild,Hparent,Hpool⟩
    iframe Ht Hparent Hchild Hpool
  unfold remain
  iintro ⟨⟨Hz,Hparent⟩,Hchild,Hpool⟩
  iexists z
  iframe Hz Hparent Hchild Hpool
  ipureintro
  exact out

theorem valid (elf : Kspace.Next.ImageOK img)
    (h : Inputs img b owner s a fresh old word xs)
    (request : Request b s u a l rank d source hi i)
    (deep : 384 ≤ d) (one : Cached.Fresh b root pool fresh) :
    (contract (GF := GF) cpu real pool img b owner s u a fresh old word l rank d i source hi xs).Valid
      phys (Tree.token cpu b rsw) cpu cfg := by
  obtain ⟨c,sent,call,rfl⟩ := request.trace
  have ready := h.invocation p request sent call deep
  have ra : jumpPc (c.regs.get 1) = Cursor.Child.afterPC := by
    rw [sent.registers.2.1]
    decide +kernel
  have run := callback (rsw := rsw) (real := real) cpu hc image p cov ram elf ready one
    Cursor.Child.afterPC ra (fun _ => 0)
  unfold Binary.Contract.Valid
  dsimp only [contract,installed]
  apply run.consequence .rfl
  iintro ⟨%z,%out,Hz,Hparent,Hchild,Hpool⟩
  iexists z
  iframe Hz Hparent Hchild Hpool
  ipureintro
  exact out.cursor p request sent deep

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
