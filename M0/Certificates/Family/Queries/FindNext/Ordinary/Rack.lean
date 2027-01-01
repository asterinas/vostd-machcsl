import M0.Certificates.Family.Queries.FindNext.Ordinary.Batch
import M0.Certificates.Family.Queries.FindNext.Ordinary.Full

/-! The split iterator can change its own fields and scratch frame.
The comparison record and saved caller registers remain separated from both. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot assign)
open SkipEnter (load move)
open SkipReturn.Search (slot value)
open Pattern (Arg Params)
set_option maxHeartbeats 5800000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j limit len n m k size : Nat} {s t u : Model} {r : Regs} {xs ys zs : Cells}
  {p a : PAddr} {v : Value} {name : Fdt.Name}

/-- Byte accesses occur at subfields of the iterator's initialized words. -/
structure Space (d : Data) (w : Window) : Prop extends Area d w where
  mark : Writable d (bp w+208) 1
  fst : Writable d (bp w+224) 1
  snd : Writable d (bp w+225) 1
  adjacent : offset (bp w+225) = offset (bp w+224)+1

def Still (w : Window) (xs ys : Cells) :=
  ∀ c ∈ xs, (offset (bp w) ≤ c.pos ∧ c.pos+c.width ≤ offset (bp w)+160) ∨
    offset (high w) ≤ c.pos → c ∈ ys

theorem Still.trans (h : Still w xs ys) (t : Still w ys zs) : Still w xs zs :=
  fun c mem ok => t c (h c mem ok) ok

theorem Still.upper (area : Area d w) (h : Survives xs ys m n)
    (early : offset (bp w)+160 ≤ m) (late : n ≤ offset (bp w)+232) : Still w xs ys := by
  intro c mem ok
  apply h c mem
  rw [area.high] at ok
  omega

theorem Still.lower (h : Survives xs ys m n)
    (early : n ≤ offset (bp w)) (late : n ≤ offset (high w)) : Still w xs ys :=
  fun c mem ok => h c mem (by omega)

theorem Still.same (w : Window) (xs : Cells) : Still w xs xs := fun _ mem _ => mem

theorem Still.atSlot (h : Still w xs ys) (area : Area d w) (sep : Separate ys) (i : Nat)
    (old : Slot xs (bp w + (OfNat.ofNat i : PAddr)) v)
    (ok : i+8 ≤ 160 ∧ i%8 = 0 := by decide) :
    Slot ys (bp w + (OfNat.ofNat i : PAddr)) v := by
  have eq := area.atOff i (by omega)
  refine ⟨old.legalAt,old.stack,sep.lookupOf (by decide) (h _ (member old.known) (.inl ?_))⟩
  simp only [eq]
  omega

theorem Still.info (h : Still w xs ys) (area : Area d w) (sep : Separate ys)
    (old : Info xs w j len size) : Info ys w j len size :=
  ⟨⟨h.atSlot area sep 48 old.saved,h.atSlot area sep 56 old.count,
    ⟨h.atSlot area sep 64 old.key.path,h.atSlot area sep 72 old.key.width⟩,
    h.atSlot area sep 32 old.aligned⟩,h.atSlot area sep 24 old.plain,h.atSlot area sep 40 old.text⟩

theorem Still.kept (h : Still w xs ys) (area : Area d w) (sep : Separate ys) : Kept w xs ys :=
  fun i _ old => ⟨old.legalAt,old.stack,sep.lookupOf (by decide)
    (h _ (member old.known) (.inr (area.upper i)))⟩

def fields (j size : Nat) : List Field :=
  [⟨28,2,.lit 1⟩,⟨27,1,.lit 1⟩,⟨26,8,.lit 0x4000000040⟩,
   ⟨25,8,.lit (addr size)⟩,⟨24,8,.lit 0⟩,⟨23,8,.lit (addr size)⟩,
   ⟨22,8,.ptr (addr (j+4))⟩,⟨21,8,.lit (addr size)⟩,⟨20,8,.lit 0⟩]

def splitRet := rv_pc% KA.nodeFind [191]

structure Entry (s : Model) (w : Window) (j size : Nat) : Prop where
  ra : s.regs.get 1 = .lit splitRet
  stack : s.regs.get 2 = .lit (bp w)
  ptr : s.regs.get 10 = .lit (bp w+160)
  frame : Frame (bp w) (fields j size) s.cells

omit [Stack.Window] in
theorem ordered (j size : Nat) : Ordered 20 29 (fields j size) := by
  simp [Ordered,fields]

theorem planted (area : Area d w) (sep : Separate xs) :
    Frame (bp w) (fields j size) (plant (bp w) (fields j size) xs) ∧
      Still w xs (plant (bp w) (fields j size) xs) := by
  obtain ⟨frame,keep⟩ := batch area.off (by decide : 29 ≤ 30) (ordered j size) sep
  exact ⟨frame,.upper area keep (by omega) (by omega)⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
