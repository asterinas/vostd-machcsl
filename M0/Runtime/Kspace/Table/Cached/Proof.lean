import M0.Runtime.Kspace.Table.Reserve.Link
import M0.Runtime.Kspace.Table.Cached.Preserve
import M0.Runtime.Kspace.Table.AllocEntry.Success.Link
import M0.Runtime.Kspace.Table.Cached.Protect

/-! One iteration of the real allocator-backed root loop. The postcondition
returns the updated parent and the cleared child separately, with the other
children and the remaining physical RAM still owned by the caller. -/
namespace M0.Runtime.Kspace.Table.Cached
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
omit [BootWindow] in
include ram in
theorem Fresh.take (fresh : Fresh b root r a) (real : BootImage) :
    real.pool r.free ⊢@{IProp GF} block a 4096 (fun j => real.byte (a.toNat + j)) ∗
      real.pool (r.takeRange a 4096).free := by
  have mem := ram.contains fresh.2.1.inside
  refine real.pool_bytes curCtx _ _ _ mem ?_ fresh.2.2 (fun _ hp => hp)
  intro j hj
  rw [(BootImage.ram_offset mem j hj).2]

include hc image p cov ram

variable {y : Pool.Transfer.Pools.View}

/-- A successful allocation returns to the same entry constructor on
a cache hit and on a refill. Consume the new page from the remaining
RAM exactly once, leaving the old children framed throughout. -/
theorem install {n : BitVec 16} (back : AllocEntry.Success.Input b s v root a d i l n)
    (ra : s.regs.get 1 = Enter.resumePC) (fresh : Fresh b root r a)
    (f : Bytes) (used : List PAddr) (real : BootImage) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocReturn
      iprop(v.own cpu ∗ block root 4096 f ∗ real.pool r.free ∗ children used)
      AllocEntry.Success.rows Advance.entry
      iprop(∃ t : State, ⌜AllocEntry.Returned b s t root a d n ∧
          AllocEntry.Success.Effect b root a d v.mem t.mem⌝ ∗
        (t.own cpu ∗ block root 4096 (Loop.insert f i a)) ∗
          real.pool (r.takeRange a 4096).free ∗ children (a :: used)) := by
  let g := fun j => real.byte (a.toNat + j)
  have take := fresh.take (GF := GF) ram real
  have last := AllocEntry.Success.valid (rsw := rsw) cpu hc image p cov ram back f g
  unfold Binary.Contract.Valid at last
  dsimp only [AllocEntry.Success.contract] at last
  rw [ra,show jumpPc Enter.resumePC = Advance.entry by decide +kernel] at last
  let rest := iprop(real.pool (r.takeRange a 4096).free ∗ children (GF := GF) used)
  unfold AllocEntry.Success.updated AllocEntry.Install.updated at last
  dsimp only [children,Loop.insert]
  apply (last.frame rest).consequence
  · unfold rest
    iintro ⟨Hv,Hroot,Hpool,Hused⟩
    icases take $$ Hpool with ⟨Ha,Hrem⟩
    iframe Hv Ha Hroot Hrem Hused
  unfold rest
  iintro ⟨⟨%t,%out,Ht,Hroot,Ha⟩,Hrem,Hused⟩
  iexists t
  iframe Ht Hroot Hrem Ha Hused
  ipureintro
  exact out

theorem invoke {history : Refill.History} (elf : Next.ImageOK img) (room : AllocEntry.Room d) (low : 48 ≤ d)
    {inv dest : Inventory} {regs : RegMap} {f : Bytes} {cnt : BitVec 16}
    (step : Take b root inv a dest)
    (h : Loop.Supplied (supply (GF := GF) y img b root real history) b regs root d i x l cnt inv s)
    (inner : l ≠ 1) (_limit : cnt.toNat ≤ i) (zero : Enter.selected f i = 0)
    (args : Enter.Args s root (AllocEntry.top d) i (Enter.selected f i)) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Enter.exitPC
      (Loop.resources (supply y img b root real history) cpu inv root f s) code Advance.entry
      iprop(∃ t : State, ⌜Loop.Filled (supply (GF := GF) y img b root real history) b s root a d cnt dest t⌝ ∗
        Loop.resources (supply y img b root real history) cpu dest root (Loop.insert f i a) t) := by
  cases step with
  | @pop r xs used a old fresh unique other =>
    obtain ⟨iter,live,reserve,archive,spare⟩ := h
    change Ready img b ⟨r,a :: xs,used,old⟩ s.mem at live
    change Archive b root y used (a :: xs) s.mem at archive
    have away := spare a (by exact List.mem_cons_self)
    have tail : ∀ z ∈ xs, Reserve.Away y z :=
      fun z mem => spare z (List.mem_cons_of_mem _ mem)
    have ready := AllocEntry.ready args iter.live.space iter.room iter.slot iter.level
    obtain ⟨u,first,call⟩ := AllocEntry.run (rsw := rsw) cpu hc image p cov ram ready
      (img := img) ⟨inner,by rw [zero]; decide,live.ro,elf⟩
    have store := reserve.stack p call.writes room.below
    have pages := live.pages.stack p call.writes room.below
    change Pages b u.mem (a::xs).reverse old at pages
    rw [List.reverse_cons] at pages
    obtain ⟨v,second,served⟩ := Pages.serve cpu hc image (Tree.access cpu hc b rsw) p pages room
      low (call.space iter.live.space) ((call.upper 3 (by decide)).trans iter.gp) call
    have preserved := (archive.stack p call.writes room.below).served p served low
    have back := served.resume p ready call iter.count iter.region fresh.2.1 fresh.1 low
    have after : Ready img b ⟨r.takeRange a 4096,xs,a::used,old-4096⟩ v.mem :=
      ⟨served.rest,(fun {_ _} hit => served.ro low (call.ro room live.ro) hit),
        live.cell.imp fun _ cell => served.isa low (cell.stack call.writes room.endBound)⟩
    have last := install (rsw := rsw) cpu hc image p cov ram back args.ra fresh f used real
    let keep := iprop(block root 4096 f ∗ real.pool r.free ∗ children (GF := GF) used)
    have path := (first.frame keep).append ((second.frame keep).append last)
    dsimp only [Loop.resources,supply,assets,Loop.Filled]
    apply path.consequence
    · unfold keep
      iintro ⟨⟨Hs,Hroot⟩,Hpool,Hused⟩
      iframe Hs Hroot Hpool Hused
    iintro ⟨%t,%out,Ht,Hrem⟩
    iexists t
    iframe Ht Hrem
    ipureintro
    exact ⟨out.1,acquired after p room low iter.slot back.request.frame unique other out.2,
      store.served p low served iter.slot away out.2,away,
      preserved.acquire p room (by omega) back.request.frame fresh.1 unique away out.2,tail⟩

end M0.Runtime.Kspace.Table.Cached
