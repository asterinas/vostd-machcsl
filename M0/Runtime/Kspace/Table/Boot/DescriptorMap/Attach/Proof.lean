import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Attach.Spec
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Proof

/-! One nonempty cache slot supplies one child. The caller owns the
parent page, and the stack reference selects its currently live guard. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Attach
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear DirectMap
open Cursor.Dfs.Start (Depth)
open Report (Word)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z c : State} {a child word : PAddr}
    {img : Image} {inv : Cached.Inventory} {l : Depth} {i : Nat} {n : BitVec 16}
    {g : Cursor.New.Pack.Guard} {real : BootImage}

theorem split (enough : 1 ≤ inv.pending.length) :
    inv.pending = fresh inv :: (spent inv).pending ∧
    (spent inv).pool = inv.pool.takeRange (fresh inv) 4096 ∧
    (spent inv).count = inv.count - 4096 := by
  rcases inv with ⟨r,_ | ⟨addr,xs⟩,used,count⟩
  · contradiction
  exact ⟨rfl,rfl,rfl⟩

theorem freshAt (usable : Cached.Usable b a inv) (enough : 1 ≤ inv.pending.length) :
    Cached.Fresh b a inv.pool (fresh inv) ∧ fresh inv ∉ (spent inv).pending.reverse := by
  have order := (split enough).1
  have sep := usable.disjoint
  rw [order] at sep
  refine ⟨usable.fresh _ (by rw [order]; exact List.mem_cons_self),?_⟩
  intro bad
  have clash := (List.pairwise_cons.mp sep).1 _ (List.mem_reverse.mp bad)
  unfold apart at clash
  omega

theorem picked (usable : Cached.Usable b a inv) (enough : 1 ≤ inv.pending.length)
    (away : child ∉ inv.pending.reverse) :
    Cached.Fresh b a inv.pool (fresh inv) ∧
    fresh inv ∉ (spent inv).pending.reverse ∧
    child ∉ (spent inv).pending.reverse := by
  obtain ⟨one,rest⟩ := freshAt usable enough
  rw [List.mem_reverse,(split enough).1] at away
  exact ⟨one,rest,fun bad => away (List.mem_cons_of_mem _ (List.mem_reverse.mp bad))⟩

theorem Ready.picked (h : Ready img b v a child word l inv i n) :
    Cached.Fresh b a inv.pool (fresh inv) ∧
    fresh inv ∉ (spent inv).pending.reverse ∧
    child ∉ (spent inv).pending.reverse :=
  Attach.picked h.usable h.enough h.away

theorem Ready.invocation (h : Ready img b v a child word l inv i n) :
    Allocate.Invocation img b a v child (fresh inv) inv.count word l.level n
      callDepth entrySP (refPtr l) i (spent inv).pending.reverse := by
  have stock := h.stock
  have away := h.away
  rw [(split h.enough).1,List.reverse_cons] at stock away
  refine ⟨⟨h.gp,h.mapped,h.picked.1.2.1,stock,away,h.picked.2.1⟩,
    directSite,h.call,h.held,h.count,h.index,h.bound,?_,?_⟩ <;> cases l <;> decide +kernel

abbrev Result (img : Image) (b : BootConfig) (v z : State) (a child word : PAddr)
    (l : Depth) (inv : Cached.Inventory) (n : BitVec 16) :=
  Allocate.Completion img b a v z child (fresh inv) inv.count word l.level n
    callDepth entrySP (refPtr l) (spent inv).pending.reverse

theorem Ready.attached (h : Ready img b v a child word l inv i n)
    (out : Result img b v z a child word l inv n)
    (held : Cursor.Lock.HeldAt b z.mem (fresh inv) (l.level-1))
    (zero : Word z.mem (Slot.pa b (fresh inv) 0) 2 0) :
    Attached img b v z a child word l inv n := by
  obtain ⟨y,back,rfl⟩ := out.trace
  obtain ⟨one,away,other⟩ := h.picked
  have same := AllocEntry.restored back.ready
  have balance := (split h.enough).2.2
  exact ⟨same,back.tag,back.value,(same 2 (by decide)).trans h.call.stack,
    (same 3 (by decide)).trans h.gp,(same 1 (by decide)).trans h.ra,back.space,
    fun old lo hi => CallbackReturn.keep (z := y) back old lo hi,
    out.parent,out.count,held,zero,one.2.1,by rw [balance]; exact out.stock,
    h.usable.spend 1,away,other,by rw [balance]; exact out.debit,out.locks,
    h.waiting.spend (CallbackReturn.keep (z := y) back h.waiting.root (by decide +kernel)
      (by decide +kernel)) (split h.enough).1 out.idle⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem valid (f : Bytes) (elf : Kspace.Next.ImageOK img) (h : Ready img b v a child word l inv i n) :
    (contract (GF := GF) cpu real img b v a child word l inv i n f).Valid
      phys (Tree.token cpu b rsw) cpu cfg := by
  have ra : jumpPc (v.regs.get 1) = Vacancy.resumePC := by rw [h.ra]; decide +kernel
  have run := Allocate.callback (rsw := rsw) (real := real) cpu hc image p cov ram elf
    h.invocation h.picked.1 Vacancy.resumePC ra f
  unfold Binary.Contract.Valid
  dsimp only [contract,page,rows,tested]
  rw [(split h.enough).2.1]
  apply run.consequence .rfl
  unfold State.own
  iintro ⟨%z,%out,⟨Hr,Hm⟩,Hparent,Hchild,Hpool⟩
  ihave %fields := Allocate.claimedHeader p out.claim $$ Hm
  iexists z
  iframe Hr Hm Hparent Hchild Hpool
  ipureintro
  exact h.attached out fields.1 fields.2

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Attach
