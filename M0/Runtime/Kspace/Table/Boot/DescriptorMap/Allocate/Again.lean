import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Inventory
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Stage

/-! When a second frame is needed, the node just allocated is the
parent for the next invocation. The original child remains the caller's
resource and is never removed from the pool again. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear
open Cursor.Child (arg refPtr)
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {x : BitVec 32} {i d : Nat} {xs : List PAddr}

open Linear.Fill
variable {r : FreeRAM} {real : BootImage}

theorem layout : Cursor.New.Layout cursorDepth := ⟨cursorRoom,by decide +kernel⟩

theorem secondInputs (first : First img b t u r a word)
    (pair : Pair b r a (t.regs.get 9) (child b r a) (grandchild b r a) xs)
    (gp : t.regs.get 3 = KA.cpuLocal) :
    Inputs img b a u (child b r a) (grandchild b r a) ((reserve b r a).count-4096) word
      (reserve b r a).pending.tail.tail.reverse := by
  have stock := first.stock
  rw [pendingTail,pair.order,List.tail_cons,List.reverse_cons] at stock
  rw [pair.order]
  refine ⟨first.gp.trans gp,pair.one.2.1,pair.two.2.1,stock,?_,pair.secondSpent⟩
  have away := pair.firstSpent
  rw [List.reverse_cons] at away
  exact away

theorem firstChoice (b : BootConfig) :
    Cursor.Child.Advance.descend 2 (descriptorLevel b) (descriptorStart b) (descriptorEnd b) =
      deeper b := by
  simp only [Cursor.Child.Advance.descend,deeper,true_and]
  rfl

theorem lastChoice (b : BootConfig) :
    Cursor.Child.Advance.descend 1 (descriptorLevel b) (descriptorStart b) (descriptorEnd b) =
      false :=
  stopAtOne _ _ _

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem firstStage (small : Cursor.wide b.limit = false) (h : Probed img b s t r a x word)
    (out : Allocated img b t v r a word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Child.afterPC
      iprop(v.own cpu ∗ block (child b r a) 4096 (fun _ => 0)) transferRows
      (Cursor.Child.Advance.target (deeper b))
      iprop(∃ z : State, ⌜First img b t z r a word⌝ ∗ z.own cpu ∗ block (child b r a) 4096 (fun _ => 0)) := by
  obtain ⟨_,pair⟩ := out.pairAt
  have away : t.regs.get 9 ∉ pendingTail b r a := by
    have seen := (h.resources p cov small).2.2.1
    intro bad
    exact seen (List.mem_reverse.mpr (List.mem_of_mem_tail (List.mem_reverse.mp bad)))
  have path := transfer (rsw := rsw) cpu hc image p cov ram out.toReturned (interval h p small)
    layout (.inr rfl) away pair.firstAway pair.one.2.1
  rw [firstChoice,level small] at path
  exact path

theorem secondStage (elf : Kspace.Next.ImageOK img) (gp : t.regs.get 3 = KA.cpuLocal)
    (first : First img b t u r a word) (go : deeper b = true)
    (pair : Pair b r a (t.regs.get 9) (child b r a) (grandchild b r a) xs) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Child.savePC
      iprop(u.own cpu ∗ block (child b r a) 4096 (fun _ => 0) ∗ real.pool (rest b r a).free)
      secondRows Cursor.Lock.savePC
      iprop(∃ z : State, ⌜Last img b u z r a word⌝ ∗ z.own cpu ∗
        block (grandchild b r a) 4096 (fun _ => 0) ∗ block (child b r a) 4096 (innerPage b r a) ∗
        real.pool (resultPool b r a).free) := by
  have initial := secondInputs first pair gp
  have missing := first
  unfold First at missing
  rw [go] at missing
  rw [(afterTwo pair go).2.2]
  exact inheritedStage (rsw := rsw) (real := real) cpu hc image p cov ram elf
    initial missing layout (by decide +kernel) pair.two

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
