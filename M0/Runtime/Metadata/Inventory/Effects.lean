import M0.Runtime.Metadata.Inventory.Spec
import M0.Runtime.Metadata.Scan.Coverage
import M0.Runtime.Metadata.Construct.Post
import M0.Runtime.Metadata.Scan.Link
import M0.Runtime.Metadata.Mark.Construct

/-! A segment updates disjoint descriptor cells. A scan step only
writes the iterator scratch area. Compose these effects without a
frame-count bound or any assumption about which intervals exist. -/
namespace M0.Runtime.Metadata.Inventory
open MachCSL M0.Early Allocation Borrow
open FrameMeta (metaSP)
open Scan (Item Model model Progress)

set_option maxRecDepth 32768
set_option maxHeartbeats 1300000

def Remaining (b : BootConfig) (m : Model) (xs : List Item) (mem : Memory) : Prop :=
  ∀ i ∈ xs, Construct.Fresh b (m.piece i) mem

structure Effects (b : BootConfig) (m : Model) (xs : List Item) (s t : State) : Prop where
  sp : t.regs.get 2 = metaSP
  gp : t.regs.get 3 = s.regs.get 3
  inputs : Scan.Inputs m t.mem
  source : Mark.Source b t
  shape : Shape s.mem t.mem
  preserved : Preserves s t
  cell : ∀ a, Slot.Frame b a → Outside m xs a → Slot.Cell b s.mem a → Slot.Cell b t.mem a
  retain : ∀ a, Slot.Frame b a → Outside m xs a → Fill.Owned b s.mem a → Fill.Owned b t.mem a
  occupied : ∀ i ∈ xs, Construct.Occupied b (m.piece i) t.mem

variable {b : BootConfig} {m : Model} {c : Pools.Cursors} {r : FreeRAM}
    {s u v t : State} {a : PAddr} {i j : Item} {xs : List Item}

theorem scanRetain (p : Plan b) (edit : Progress s t) (f : Slot.Frame b a)
    (old : Fill.Owned b s.mem a) : Fill.Owned b t.mem a :=
  old.keep edit.edit (f.below p)

theorem apartPieces (p : Plan b) (supply : Captured.Supply b c r)
    (suffix : i::xs <:+ (model b c).pieces) (mem : j ∈ xs)
    (first : ((model b c).piece i).contains a) : ¬((model b c).piece j).contains a := by
  intro later
  exact (Nat.lt_irrefl a.toNat) (Scan.distinct p supply suffix mem first later)

theorem Remaining.rest (p : Plan b) (supply : Captured.Supply b c r)
    (suffix : i::xs <:+ (model b c).pieces) (h : Remaining b (model b c) (i::xs) s.mem)
    (seg : Construct.Post b ((model b c).piece i) s u) (scan : Progress u v) :
    Remaining b (model b c) xs v.mem := by
  intro j mem a hit frame
  have other : ¬((model b c).piece i).contains a :=
    fun first => apartPieces p supply suffix mem first hit
  exact scan.cell p frame (seg.cell p frame other (h j (.tail _ mem) a hit frame))

theorem Effects.nil (inputs : Scan.Inputs m s.mem) (regs : Scan.Constants s.regs)
    (source : Mark.Source b s) : Effects b m [] s s :=
  ⟨regs.sp,rfl,inputs,source,.refl _,fun old _ => old,fun _ _ _ h => h,fun _ _ _ h => h,by simp⟩

theorem Effects.cons (p : Plan b) (supply : Captured.Supply b c r)
    (suffix : i::xs <:+ (model b c).pieces)
    (seg : Construct.Post b ((model b c).piece i) s u) (scan : Progress u v)
    (rest : Effects b (model b c) xs v t) : Effects b (model b c) (i::xs) s t := by
  have tail {a} (out : Outside (model b c) (i::xs) a) : Outside (model b c) xs a :=
    fun j mem => out j (.tail _ mem)
  refine ⟨rest.sp,rest.gp.trans (scan.gp.trans (seg.regs 3)),rest.inputs,rest.source,
    (seg.shape.trans scan.edit.toShape).trans rest.shape,?_,?_,?_,?_⟩
  · intro a n x old ok
    obtain ⟨push,spill,result,before,scratch⟩ := ok
    exact rest.preserved (scan.edit.keep (seg.keep p old push spill result before) scratch)
      ⟨push,spill,result,before,scratch⟩
  · intro a frame out old
    exact rest.cell a frame (tail out)
      (scan.cell p frame (seg.cell p frame (out i (.head _)) old))
  · intro a frame out old
    exact rest.retain a frame (tail out)
      (scanRetain p scan frame (seg.retain p frame (out i (.head _)) old))
  intro j mem a hit frame
  rcases List.mem_cons.mp mem with eq | later
  · subst j
    exact rest.retain a frame (fun _ h => apartPieces p supply suffix h hit)
      (scanRetain p scan frame (seg.occupied p a hit frame))
  exact rest.occupied j later a hit frame

end M0.Runtime.Metadata.Inventory
