import M0.Certificates.Family.Queries.FindNext.Ordinary.Locate

/-! Both split outcomes advance the iterator position. Its original start,
length, delimiter and flags survive until the caller has read them. -/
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

def metadata (size : Nat) : List Field :=
  [⟨20,8,.lit 0⟩,⟨21,8,.lit (addr size)⟩,⟨26,8,.lit 0x4000000040⟩,⟨28,2,.lit 1⟩]

structure Holds (xs : Cells) (r : Regs) (w : Window) (size : Nat) : Prop where
  slots : Frame (bp w) (metadata size) xs
  kept : Frame (base w) (spills r) xs

def update (w : Window) (xs : Cells) (p : PAddr) :=
  (Cell.mk (offset (bp w+192)) 8 (.lit p)).put xs

theorem cursor (h : Inside s r w j size) (area : Area d w) (p : PAddr) :
    Holds (update w s.cells p) r w size ∧ Still w s.cells (update w s.cells p) := by
  let c : Cell := ⟨offset (bp w+192),8,.lit p⟩
  have sep := h.frame.separate.put c
  have keep : Survives s.cells (update w s.cells p) (offset (bp w+192)) (offset (bp w+192)+8) :=
    Survives.put s.cells c
  have slots : Frame (bp w) (metadata size) s.cells := by
    refine ⟨h.frame.separate,?_⟩
    intro f mem
    apply h.frame.owns
    simp only [metadata,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> simp [fields]
  have eq : offset (bp w+192) = offset (bp w)+192 := area.atOff 192
  refine ⟨⟨slots.keep sep keep ?_,h.kept.above area sep keep (by rw [eq];omega)⟩,
    .upper area keep (by rw [eq];omega) (by rw [eq];omega)⟩
  intro f mem
  have shape : f.word < 30 ∧ f.word ≠ 24 ∧ f.bytes ≤ 8 := by
    simp only [metadata,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> simp
  have off : (f.place (bp w)).pos = offset (bp w) + f.word*8 := area.off ⟨f.word,shape.1⟩
  rw [off,eq]
  change _+f.bytes ≤ _ ∨ _
  omega

theorem putAt {q : PAddr} {bytes : Nat} {x : Value} (area : Area d w)
    (h : Frame (base w) (spills r) xs)
    (early : offset (bp w)+160 ≤ offset q) (late : offset q+bytes ≤ offset (bp w)+232) :
    let ys := (Cell.mk (offset q) bytes x).put xs
    Frame (base w) (spills r) ys ∧ Still w xs ys := by
  have keep := Survives.put xs ⟨offset q,bytes,x⟩
  exact ⟨h.above area (h.separate.put _) keep (by change offset (bp w) ≤ offset q;omega),
    .upper area keep early late⟩

def release := rv_pc% KA.splitNext [87]

structure Done (s : Model) (r : Regs) (w : Window) (j n : Nat) : Prop where
  stack : s.regs.get 2 = .lit (base w)
  ptr : s.regs.get 10 = .ptr (addr (j+4))
  count : s.regs.get 11 = .lit (addr n)
  saved : Frame (base w) (spills r) s.cells

omit [Stack.Window] in
theorem vaIter (h : r.get 8 = .lit (bp w+160)) (k : BitVec 12) (x : PAddr)
    (off : (160:PAddr)+k.signExtend 64 = x := by decide +kernel) :
    (r.get 8).add (.lit (k.signExtend 64)) = some (.lit (bp w+x)) := by
  rw [h,Value.add,BitVec.add_assoc,off]

theorem metaWord (area : Area d w) (h : Frame (bp w) (metadata size) xs)
    (k : BitVec 12) (i : Nat) (v : Value) (small : i < 27 := by decide)
    (haveWord : Field.mk i 8 v ∈ metadata size := by simp [metadata])
    (off : (160:PAddr)+k.signExtend 64 = addr (i*8) := by decide +kernel) :
    fetch d xs .ld (.lit ((bp w+160)+k.signExtend 64)) = some v := by
  rw [BitVec.add_assoc,off]
  exact (h.read (area.word ⟨i,small⟩) haveWord).load

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
