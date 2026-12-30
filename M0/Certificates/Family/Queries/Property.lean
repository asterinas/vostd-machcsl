import M0.DeviceTree.Node.Group
import M0.Certificates.Family.Queries.Plan
import M0.Certificates.Family.Queries.Property.Blocks

/-! Translate the FDT header format into the guard and result of the
linked header reader. The caller supplies the tag and the cursor. The
next routine is responsible for the bounds and contents of the name. -/
namespace M0.Runtime.Reloc.Family.Queries.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt Pattern
open Node.Property (Four)
open M0.Rust.Fdt (u sx)

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace Header

theorem len_eq (z : Header) : z.len.toNat = z.size.value.toNat := by
  rw [len, Four.decoded, BitVec.toNat_setWidth_of_le (by decide)]

theorem padded_eq (z : Header) : z.padded.toNat = Fdt.align4 z.size.value.toNat := by
  rw [padded, len, Four.decoded, Node.Property.align, Node.Property.paddedSize_eq]

theorem remaining_eq (z : Header) (h : 12 ≤ z.left.toNat) :
    z.remaining.toNat = z.left.toNat - 12 := by
  rw [remaining, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub]
  change (2^64 - 12 + z.left.toNat)%(2^64) = _
  omega

variable [w : Stack.Window] {z : Header} {dt : File} {h : Mask} {d : Data}

/-- The slice need only be large enough to contain the padded payload.
No byte of the payload or strings block is inspected here. -/
def Fits (z : Header) (dt : File) (h : Mask) (d : Data) : Prop :=
  z.pos.toNat + z.left.toNat ≤ dt.size ∧ dt.size < 2^64 ∧
  12 + Fdt.align4 (Fdt.word dt (z.pos.toNat+4)) ≤ z.left.toNat ∧
  h.outside (z.pos.toNat+4) 8 ∧
  writable d (z.cursor+0) = true ∧ writable d (z.cursor+8) = true

instance (z : Header) (dt : File) (h : Mask) (d : Data) : Decidable (z.Fits dt h d) := by
  unfold Fits
  infer_instance

private theorem byte_ok (ok : z.Fits dt h d) (text : d.text = Dtb.byte dt)
    (size : d.size = dt.size) (rd : Reg) (i : Nat) (hi : i < 8) (signed : Bool) :
    let b := Dtb.byte dt (z.pos.toNat+4 + i)
    (Effect.load (if signed then .lb else .lbu) rd (z.pos + BitVec.ofNat 64 (4 + i))
      (if signed then sx b else u b)).valid h d = true := by
  obtain ⟨file,lim,bound,mask,_⟩ := ok
  have off : (z.pos + BitVec.ofNat 64 (4 + i)).toNat = z.pos.toNat+4 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have permit := Mask.sub mask hi
  have room : readable d (z.pos + BitVec.ofNat 64 (4 + i)) 1 = true := by
    simp [readable,off,size]
    omega
  have one (r : Bytes) (j : Nat) : Early.read r j 1 = r j := by simp [Early.read]
  cases signed <;> refine Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true ?_⟩
  · exact decide_eq_true (show h.outside _ 1 by rw [off]; exact permit)
  · rw [fetch,ite_eq_left (by exact room)]
    change some (Value.lit (u (Early.read d.text _ 1))) = _
    rw [one,off,text]
    rfl
  · exact decide_eq_true (show h.outside _ 1 by rw [off]; exact permit)
  · rw [fetch,ite_eq_left (by exact room)]
    change some (Value.lit (sx (Early.read d.text _ 1))) = _
    rw [one,off,text]
    rfl

private theorem core_ok (rd : Reg) (v : Value) (nz : rd ≠ 0) :
    (Effect.core rd v).valid h d = true := by
  exact decide_eq_true nz

theorem valid (ok : z.Fits dt h d) (text : d.text = Dtb.byte dt) (size : d.size = dt.size)
    (x : z.size = Four.bytes dt (z.pos.toNat+4)) (y : z.name = Four.bytes dt (z.pos.toNat+8)) :
    z.sizeSteps.all (Effect.valid h d) = true ∧ z.nameSteps.all (Effect.valid h d) = true ∧
    z.cursorSteps.all (Effect.valid h d) = true := by
  have bound := ok.2.2.1
  rw [← Four.word, ← x] at bound
  have rem := z.remaining_eq (by omega)
  have len : z.remaining.ult z.len = false := by
    simp only [BitVec.ult,decide_eq_false_iff_not,rem,len_eq]
    unfold Fdt.align4 at bound
    omega
  have pad : z.remaining.ult z.padded = false := by
    simp only [BitVec.ult,decide_eq_false_iff_not,rem,padded_eq]
    omega
  have b := byte_ok ok text size
  refine ⟨?_,?_,?_⟩
  · simp (disch := decide) only [sizeSteps,List.all_cons,List.all_nil,core_ok,
      Bool.true_and,Bool.and_true,Bool.and_eq_true,len,x]
    exact ⟨b 13 1 (by decide) false,b 15 2 (by decide) false,
      b 16 0 (by decide) false,b 17 3 (by decide) true,rfl⟩
  · simp (disch := decide) only [nameSteps,List.all_cons,List.all_nil,core_ok,
      Bool.true_and,Bool.and_true,Bool.and_eq_true,pad,y]
    exact ⟨b 15 5 (by decide) false,b 16 6 (by decide) false,
      b 17 4 (by decide) false,b 5 7 (by decide) true,rfl⟩
  · simp (disch := decide) only [cursorSteps,List.all_cons,List.all_nil,core_ok,
      Bool.true_and,Bool.and_true,Bool.and_eq_true]
    exact ⟨rfl,ok.2.2.2.2.1,ok.2.2.2.2.2,rfl⟩

theorem run (s : Model) (ok : z.Fits dt h d) (text : d.text = Dtb.byte dt)
    (size : d.size = dt.size) (x : z.size = Four.bytes dt (z.pos.toNat+4))
    (y : z.name = Four.bytes dt (z.pos.toNat+8)) :
    Family.advance h d (Cut.freeze pc (z.seed s)) 3 = some (Cut.freeze resume (z.finish s)) := by
  obtain ⟨sz,nm,wr⟩ := valid ok text size x y
  unfold Family.advance
  rw [Cut.thaw]
  change (Family.run _ _ pc _ _).map _ = _
  rw [Family.run,z.size_ok s h d sz,Option.bind_some,Family.run,z.name_ok s h d nm,
    Option.bind_some,Family.run,z.cursor_ok s h d wr,Option.bind_some]
  rfl

/-- The machine supplies the two big-endian words to the name lookup and
the property result, and writes the next slice into the caller's frame. -/
def Decoded (dt : File) (z : Header) (s t : Model) : Prop :=
  let pos := z.pos.toNat
  let len := Fdt.word dt (pos+4)
  let used := 12 + Fdt.align4 len
  t.regs.get 9 = .lit (BitVec.ofNat 64 len) ∧
  t.regs.get 18 = .ptr (BitVec.ofNat 64 (pos+12)) ∧
  t.regs.get 10 = .lit z.tree ∧
  t.regs.get 11 = .lit (BitVec.ofNat 64 (Fdt.word dt (pos+8))) ∧
  t.cells = (Cell.mk (offset (z.cursor+8)) 8 (.lit (BitVec.ofNat 64 (z.left.toNat-used)))).put
    ((Cell.mk (offset (z.cursor+0)) 8 (.ptr (BitVec.ofNat 64 (pos+used)))).put s.cells)

theorem decoded (s : Model) (ok : z.Fits dt h d)
    (x : z.size = Four.bytes dt (z.pos.toNat+4)) (y : z.name = Four.bytes dt (z.pos.toNat+8)) :
    Decoded dt z s (z.finish s) := by
  have bound := ok.2.2.1
  rw [← Four.word, ← x] at bound
  have rem := z.remaining_eq (by omega)
  have rest : (z.remaining - z.padded).toNat =
      z.left.toNat - (12 + Fdt.align4 z.size.value.toNat) := by
    rw [BitVec.toNat_sub,rem,padded_eq]
    omega
  have noWrap : z.remaining.ult (z.remaining - z.padded) = false := by
    rw [BitVec.ult,decide_eq_false_iff_not,rem,rest]
    omega
  have bytePtr : z.pos + 12 = BitVec.ofNat 64 (z.pos.toNat + 12) := by
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat]; rfl
  have nextPtr : z.pos + 12 + z.padded =
      BitVec.ofNat 64 (z.pos.toNat + (12 + Fdt.align4 z.size.value.toNat)) := by
    rw [← padded_eq,← Nat.add_assoc,BitVec.ofNat_add,BitVec.ofNat_toNat,bytePtr]
    simp
  unfold Decoded
  dsimp only
  rw [← Four.word,← x,← Four.word,← y]
  refine ⟨?_,?_,?_,?_,?_⟩
  · change Value.lit z.len = _
    rw [← z.len_eq,BitVec.ofNat_toNat]
    simp
  · change Value.ptr (z.pos+12) = _
    rw [bytePtr]
  · change Value.lit (0 + z.tree) = _
    simp
  · change Value.lit z.nameOffset = _
    rw [nameOffset,Four.decoded,BitVec.ofNat_toNat]
  · let r := z.remaining - z.padded
    change (Cell.mk (offset (z.cursor+8)) 8 (.lit (r &&&
      ((if z.remaining.ult r then 1 else 0) + (-1))))).put
        ((Cell.mk (offset (z.cursor+0)) 8 (.ptr (z.pos + 12 + z.padded))).put s.cells) = _
    unfold r
    rw [noWrap,ite_eq_right (by decide),nextPtr,← rest,BitVec.ofNat_toNat]
    rw [show ((0 : PAddr) + (-1)) = BitVec.allOnes 64 by decide,BitVec.and_allOnes]
    simp

end Header

variable [w : Stack.Window]

def plan (dt : File) (d : Data) (text : d.text = Dtb.byte dt := by rfl)
    (size : d.size = dt.size := by rfl)
    (mask : Mask := scanMask dt) : Plan dt d 3 mask where
  apply c :=
    let z := header dt c.model
    if ISA.same c (Cut.freeze Header.pc (z.seed c.model)) && decide (z.Fits dt mask d)
    then some (Cut.freeze Header.resume (z.finish c.model))
    else none
  sound := by
    intro c t ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i good
    obtain ⟨start,fits⟩ := Bool.and_eq_true_iff.mp good
    cases ok
    exact (congrArg (fun u => Family.advance mask d u 3) (ISA.same_eq start)).trans
      (Header.run c.model (of_decide_eq_true fits) text size rfl rfl)

/-- A successful parser walk supplies Item via Node.Property.ofWalk.
The file header and that item imply both length checks, including the
padding. The only remaining checks concern the live input cut, the
masked region and the two stack writes. -/
theorem plan_of_item {dt : File} {d : Data} {c : Cut} {j : Nat} {key : Fdt.Name}
    {fh : Fdt.Header} (file : Fdt.header dt = some fh) (item : Node.Property.Item dt j key)
    (text : d.text = Dtb.byte dt) (size : d.size = dt.size)
    (entry : c = Cut.freeze Header.pc ((header dt c.model).seed c.model))
    (pos : (header dt c.model).pos.toNat = Fdt.word dt 8 + j)
    (left : (header dt c.model).left.toNat = Fdt.word dt 36 - j)
    (outside : (scanMask dt).outside (Fdt.word dt 8 + j + 4) 8)
    (ptr : writable d ((header dt c.model).cursor + 0) = true)
    (len : writable d ((header dt c.model).cursor + 8) = true) :
    ∃ t, (plan dt d text size).apply c = some t ∧
      Family.advance (scanMask dt) d c 3 = some t ∧ t.pc = Header.resume ∧
      Header.Decoded dt (header dt c.model) c.model t.model ∧
      ∃ off, t.model.regs.get 11 = .lit (BitVec.ofNat 64 off) ∧
        off < Fdt.word dt 32 ∧ Node.Property.lookup dt off = some key := by
  have fileBounds : Fdt.word dt 8 + Fdt.word dt 36 ≤ dt.size ∧ dt.size < 2^64 := by
    unfold Fdt.header at file
    obtain ⟨_,total,file⟩ := Option.bind_eq_some_iff.mp file
    obtain ⟨_,_,file⟩ := Option.bind_eq_some_iff.mp file
    obtain ⟨_,ends,_⟩ := Option.bind_eq_some_iff.mp file
    have totalEq : Fdt.word dt 4 = dt.size := by
      unfold guard at total
      split at total
      case isFalse => cases total
      rename_i ok
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
    have small : Fdt.word dt 4 < 2^32 := by rw [← Four.word]; exact BitVec.isLt _
    unfold guard at ends
    split at ends
    case isFalse => cases ends
    rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    omega
  let z := header dt c.model
  have fits : z.Fits dt (scanMask dt) d := by
    have within := item.fits
    simp only [Node.Property.afterItem,Node.Property.count,Node.Property.token] at within
    unfold Header.Fits z
    rw [pos,left]
    rw [← Nat.add_assoc (Fdt.word dt 8) j 4] at within
    exact ⟨by omega,fileBounds.2,by omega,outside,ptr,len⟩
  have same : ISA.same c (Cut.freeze Header.pc (z.seed c.model)) = true := by
    simp only [ISA.same,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨⟨congrArg Cut.pc entry,congrArg Cut.regs entry⟩,congrArg Cut.cells entry⟩
  let t := Cut.freeze Header.resume (z.finish c.model)
  have applied : (plan dt d text size).apply c = some t := by
    change (if ISA.same c (Cut.freeze Header.pc (z.seed c.model)) &&
      decide (z.Fits dt (scanMask dt) d) then some t else none) = _
    rw [same,Bool.true_and,ite_eq_left (decide_eq_true fits)]
  have decoded : Header.Decoded dt z c.model t.model := by
    unfold t
    rw [Cut.thaw]
    exact Header.decoded c.model fits rfl rfl
  refine ⟨t,applied,(plan dt d text size).sound applied,rfl,decoded,
    Node.Property.keyOff dt j,?_,item.inside,item.valid⟩
  have name := decoded.2.2.2.1
  unfold z at name
  rw [pos,Nat.add_assoc] at name
  exact name

end M0.Runtime.Reloc.Family.Queries.Property
