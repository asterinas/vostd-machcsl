import M0.Runtime.Kspace.Table.Cached.Refilled

/-! The allocator supplied the first child of a batch and returned to
the table constructor. Release that child, install the seven cached
siblings, then reach the next allocator call with all earlier entries
and the exact remaining RAM. -/
namespace M0.Runtime.Kspace.Table.Cached
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Iris.BI Iris.ProofMode
open Pool.Transfer.Pools (View)

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {r : FreeRAM} {root a old : PAddr} {y : View}
    {history : Refill.History} {used : List PAddr} {m : Memory}
    {img : Image} {real : BootImage} {d i : Nat} {u v t : State} {f : Bytes}
    {x : BitVec 32} {l : BitVec 8} {n : BitVec 16} {regs : RegMap}

def resumeRows := Advance.rows ++ ((Enter.body ++ (code ++ Advance.rows)) ++ Loop.requestRows)

def filled (f : Bytes) (i : Nat) (a : PAddr) := Loop.fill f i (a :: pending a)

/-- Invariant at the next empty-cache request. The amount is the sum
of both free lists after all eight page debits. -/
structure Exhausted (img : Image) (b : BootConfig) (regs : RegMap) (t : State)
    (root : PAddr) (d i : Nat) (x : BitVec 32) (l : BitVec 8) (n : BitVec 16)
    (f : Bytes) (inv : Inventory) (y : View) (history : Refill.History) : Prop where
  trace : ∃ s, Loop.Iteration b regs s root d i x l n ∧ Reserve b s.mem root y history ∧
    Pages b s.mem [] inv.count ∧ ReadOnly img s.mem ∧ Loop.Requested b s t root d i f l
  clear : Loop.Cleared f i
  paid : inv.count.toNat = y.g.amount.toNat + y.l.amount.toNat
  free : Available b inv.pool y
  archive : Archive b root y inv.used [] t.mem
  cell : ∃ word, DirectMap.PTE.Encode.ISA t.mem word b.harts

theorem filled_clear (h : Loop.Cleared f i) (a : PAddr) :
    Loop.Cleared (filled f i a) (i+8) := by
  have last := h.afterFill (a :: pending a)
  rw [List.length_cons,length] at last
  exact last

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem resume (elf : Next.ImageOK img) (low : 48 ≤ d)
    (iter : Loop.Iteration b regs u root d i x l n)
    (back : AllocEntry.Returned b u v root a d n)
    (reserve : Reserve b m root y history)
    (pages : Pages b m (Cache.Hit.batch a 7) (old-4096)) (ro : ReadOnly img m)
    (effect : AllocEntry.Success.Effect b root a d m v.mem)
    (batch : Refilled b root r a old y) (inner : l ≠ 1)
    (small : n.toNat ≤ i) (hi : i + 8 < 512) (clear : Loop.Cleared f i)
    (real : BootImage) (used : List PAddr) (archive : Archive b root y used (a :: pending a) m)
    (cell : ∃ word, DirectMap.PTE.Encode.ISA m word b.harts) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Advance.entry
      iprop((v.own cpu ∗ block root 4096 (Loop.insert f i a)) ∗ assets real (received r a old used))
      resumeRows Next.allocator
      iprop(∃ t : State, ⌜Exhausted img b regs t root d (i+8) x l (n+8)
          (filled f i a) (finish (received r a old used)) y history⌝ ∗
        (t.own cpu ∗ block root 4096 (filled f i a)) ∗ assets real (finish (received r a old used))) := by
  let w := supply (GF := GF) y img b root real history
  let inv := received r a old used
  have calls : Loop.Calls w cpu cfg b rsw root d l :=
    Cached.calls cpu hc image p cov ram elf iter.room low history
  have reply : Loop.Filled w b u root a d n inv v :=
    ⟨back,batch.acquired p iter.room low iter.slot reserve pages ro effect archive cell⟩
  obtain ⟨s,first,ready⟩ := Loop.afterReturn hc image p cov ram calls iter (by omega) reply
    (Loop.insert f i a)
  have seq := batch.sequence (GF := GF) img real history used
  have last := Loop.continueFrom hc image p cov ram calls seq ready inner
    (Loop.noWrap small (by omega)) (by rw [length]; omega) (clear.insertAt a)
    (fun h => h.1.ro) elf
  rw [length,show i+1+7 = i+8 by omega,
    show n+1+BitVec.ofNat 16 7 = n+8 by rw [BitVec.add_assoc]; rfl] at last
  apply (first.append last).consequence .rfl
  dsimp only [Loop.resources,w,supply,filled,Loop.fill]
  iintro ⟨%t,%post,H⟩
  iexists t
  iframe H
  ipureintro
  obtain ⟨s',⟨iteration,live,stored,archive,_⟩,request⟩ := post
  exact ⟨⟨s',iteration,stored,live.pages,live.ro,request⟩,
    filled_clear clear a,batch.paid used,batch.free,archive.requested p request,
    live.cell.imp fun _ current => request.isa current⟩

end M0.Runtime.Kspace.Table.Cached
