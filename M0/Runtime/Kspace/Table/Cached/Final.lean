import M0.Runtime.Kspace.Table.Cached.Close

/-! Termination after a batch obtained with between one and eight
slots still open. The first child has already been installed. The
remaining calls use exactly the prefix needed to reach slot 512. -/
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

def finalRows := Advance.rows ++ ((Enter.body ++ (code ++ Advance.rows)) ++ Leave.rows)

def finalPage (f : Bytes) (i : Nat) (a : PAddr) :=
  Loop.fill (Loop.insert f i a) (i+1) ((pending a).take (511 - i))

def finalCache (r : FreeRAM) (a old : PAddr) (used : List PAddr) (i : Nat) :=
  spend (received r a old used) (511 - i)

theorem unusedSlots (r : FreeRAM) (a old : PAddr) (used : List PAddr) (i : Nat) :
    (finalCache r a old used i).pending = (pending a).drop (511 - i) :=
  spend_pending _ _

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem complete (elf : Next.ImageOK img) (low : 48 ≤ d)
    (iter : Loop.Iteration b regs u root d i x l n)
    (back : AllocEntry.Returned b u v root a d n)
    (reserve : Reserve b m root y history)
    (pages : Pages b m (Cache.Hit.batch a 7) (old-4096)) (ro : ReadOnly img m)
    (effect : AllocEntry.Success.Effect b root a d m v.mem)
    (batch : Refilled b root r a old y) (inner : l ≠ 1)
    (small : n.toNat ≤ i) (hi : i < 512) (last : 512 ≤ i+8) (clear : Loop.Cleared f i)
    (real : BootImage) (used : List PAddr) (archive : Archive b root y used (a :: pending a) m)
    (cell : ∃ word, DirectMap.PTE.Encode.ISA m word b.harts) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Advance.entry
      iprop((v.own cpu ∗ block root 4096 (Loop.insert f i a)) ∗ assets real (received r a old used))
      finalRows (Leave.exitPC regs)
      iprop(∃ t : State, ⌜Closed img b regs t root x l (n + BitVec.ofNat 16 (512 - i))
          (finalCache r a old used i) y history⌝ ∗
        (t.own cpu ∗ block root 4096 (finalPage f i a)) ∗
          assets real (finalCache r a old used i)) := by
  let w := supply (GF := GF) y img b root real history
  let inv := received r a old used
  have calls : Loop.Calls w cpu cfg b rsw root d l :=
    Cached.calls cpu hc image p cov ram elf iter.room low history
  have reply : Loop.Filled w b u root a d n inv v :=
    ⟨back,batch.acquired p iter.room low iter.slot reserve pages ro effect archive cell⟩
  obtain ⟨s,first,ready⟩ := Loop.afterReturn hc image p cov ram calls iter hi reply
    (Loop.insert f i a)
  have seq := takePrefix (batch.sequence (GF := GF) img real history used) (511 - i)
  have cap : 511 - i ≤ (pending a).length := by rw [length]; omega
  rw [Nat.min_eq_left cap] at seq
  have count : ((pending a).take (511 - i)).length = 511 - i := by
    rw [List.length_take,Nat.min_eq_left cap]
  have tail := Loop.complete hc image p cov ram calls seq ready inner
    (Loop.noWrap small hi) (by rw [count]; omega) (clear.insertAt a)
  rw [count,← Loop.addCount,show 511 - i+1 = 512 - i by omega] at tail
  apply (first.append tail).consequence .rfl
  dsimp only [Loop.resources,w,supply,finalCache,finalPage]
  iintro ⟨%t,%post,H⟩
  iexists t
  iframe H
  ipureintro
  exact close p post ((batch.usable used).spend _) ((batch.funded used).spend _)
    (batch.spare used _)

end M0.Runtime.Kspace.Table.Cached
