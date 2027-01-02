import M0.Certificates.Family.Queries.SkipFeature.Walk.Spec

/-! Disjoint stack slots for the cursor, FDT context and CStr temporary.
The validator may spill below the iterator's frame. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipReturn (body Label)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name}

open SkipEnter (writable address)
open private M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf from M0.Certificates.Family.Queries.SkipReturn.Memory

structure Space (f : Frame) (d : Data) : Prop where
  valid : f.valid
  ptr : Writable d (f.sp+200) 8
  len : Writable d (f.sp+208) 8
  name : Writable d (f.sp+472) 8
  size : Writable d (f.sp+480) 8
  ra : Writable d (f.localSP+24) 8
  area : SkipEnter.Validate.Buffer d f.localSP f.localSP (f.localSP+24)
  low : offset (f.localSP+24)+8 ≤ f.top

/-- Shared 32-byte adapter and 96-byte UTF-8 spill area. -/
theorem validator (top : Nat) (al : top%8 = 0) (lo : 128 ≤ top) (hi : top ≤ Stack.size)
    (wr : ∀ i < top, d.writable i = true) :
    let sp := Stack.addr top + (-32)
    Writable d (sp+24) 8 ∧ SkipEnter.Validate.Buffer d sp sp (sp+24) ∧ offset (sp+24)+8 ≤ top := by
  let localSP := Stack.addr top + (-32)
  have eq : localSP = Stack.addr (top-32) := Stack.minus (n:=32) (by omega)
  change Writable d (localSP+24) 8 ∧ SkipEnter.Validate.Buffer d localSP localSP (localSP+24) ∧
    offset (localSP+24)+8 ≤ top
  refine ⟨?_,?_,?_⟩
  · rw [eq]
    apply writable (top-32) 24 (by omega) (by omega)
    exact fun i l u => wr i (by omega)
  · have base : SkipEnter.Validate.base (Stack.addr (top-32)) = Stack.addr (top-128) := by
      change Stack.addr (top-32) + (-BitVec.ofNat 64 96) = _
      rw [Stack.minus (by omega),Nat.sub_sub]
    have off : offset (Stack.addr (top-128)) = top-128 :=
      (Stack.slot (top-128) (by omega) (by omega)).index
    have dst : offset (Stack.addr (top-32)) = top-32 :=
      (Stack.slot (top-32) (by omega) (by omega)).index
    rw [eq]
    constructor
    · intro ix
      rw [base]
      apply writable (top-128) (8 * ix.val) (by omega) (by omega)
      exact fun i l u => wr i (by omega)
    · intro ix
      rw [base,off]
      exact address (top-128) (8 * ix.val) (by omega) (by omega)
    · apply writable (top-32) 0 (by omega) (by omega)
      exact fun i l u => wr i (by omega)
    · apply writable (top-32) 8 (by omega) (by omega)
      exact fun i l u => wr i (by omega)
    · apply writable (top-32) 16 (by omega) (by omega)
      exact fun i l u => wr i (by omega)
    · rw [base,off,dst]; omega
    · have x : offset (Stack.addr (top-32)+8) = top-32+8 :=
        address (top-32) 8 (by omega) (by omega)
      omega
    · have x : offset (Stack.addr (top-32)+8) = top-32+8 :=
        address (top-32) 8 (by omega) (by omega)
      have y : offset (Stack.addr (top-32)+16) = top-32+16 :=
        address (top-32) 16 (by omega) (by omega)
      omega
    · have x : offset (Stack.addr (top-32)+16) = top-32+16 :=
        address (top-32) 16 (by omega) (by omega)
      have y : offset (Stack.addr (top-32)+24) = top-32+24 :=
        address (top-32) 24 (by omega) (by omega)
      omega
  rw [eq]
  have x : offset (Stack.addr (top-32)+24) = top-32+24 :=
    address (top-32) 24 (by omega) (by omega)
  omega

theorem Frame.space (ok : f.valid) (img : Image) (dt : File) :
    Space f (f.data img dt) := by
  obtain ⟨al,lo,hi,max⟩ := ok
  have wr (i : Nat) (h : i < f.top ∨ f.top+200 ≤ i ∧ i < f.top+216 ∨
      f.top+472 ≤ i ∧ i < f.top+488) : (f.data img dt).writable i = true := by
    change f.write i = true
    rw [Frame.write,Bool.or_eq_true,Frame.stream,Frame.name,Region.write,Region.write,
      decide_eq_true_iff,decide_eq_true_iff]
    dsimp only
    omega
  obtain ⟨ra,area,low⟩ := validator (d:=f.data img dt) f.top al (by omega) (by omega)
    (fun i lt => wr i (.inl lt))
  refine ⟨⟨al,lo,hi,max⟩,?_,?_,?_,?_,ra,area,low⟩
  · apply writable f.top 200 (by omega) (by omega)
    exact fun i l u => wr i (by omega)
  · apply writable f.top 208 (by omega) (by omega)
    exact fun i l u => wr i (by omega)
  · apply writable f.top 472 (by omega) (by omega)
    exact fun i l u => wr i (by omega)
  · apply writable f.top 480 (by omega) (by omega)
    exact fun i l u => wr i (by omega)

theorem Space.atOffset (h : Space f d) (k : Nat) (al : k%8 = 0) (hi : k ≤ 480) :
    offset (f.sp+addr k) = f.top+k :=
  address f.top k (by have := h.valid.1; omega) (by have := h.valid.2.2.1; omega)

def positions (f : Frame) (cs : Cells) (j len : Nat) : Cells :=
  (Cell.mk (offset (f.sp+208)) 8 (.lit (addr len))).put
    ((Cell.mk (offset (f.sp+200)) 8 (.ptr (addr j))).put cs)

theorem Space.position (h : Space f d) (cs : Cells) (j len : Nat) :
    Cursor f (positions f cs j len) j len := by
  refine ⟨?_,M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf h.len⟩
  apply Slot.put
  · exact M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf h.ptr
  rw [Cell.disjoint,Bool.or_eq_true]
  right
  change decide (offset (f.sp+200)+8 ≤ offset (f.sp+208)) = true
  exact decide_eq_true (Nat.le_of_eq ((congrArg (·+8) (h.atOffset 200 rfl (by decide))).trans
    (h.atOffset 208 rfl (by decide)).symm))

theorem Space.saved (h : Space f d) (old : Saved f cs) (j len : Nat) :
    Saved f (positions f cs j len) := by
  have keep (k : Nat) (al : k%8 = 0) (lo : 232 ≤ k) (hi : k ≤ 248) {v : Value}
      (slot : Slot cs (f.sp+addr k) v) : Slot (positions f cs j len) (f.sp+addr k) v := by
    have before : offset (f.sp+200) = f.top+200 := h.atOffset 200 rfl (by decide)
    have after : offset (f.sp+208) = f.top+208 := h.atOffset 208 rfl (by decide)
    have atSlot := h.atOffset k al (by omega)
    unfold positions
    apply Slot.put
    · apply slot.put
      rw [Cell.disjoint,Bool.or_eq_true]; exact .inl (decide_eq_true (show offset (f.sp+200)+8 ≤ offset (f.sp+addr k) by omega))
    rw [Cell.disjoint,Bool.or_eq_true]; exact .inl (decide_eq_true (show offset (f.sp+208)+8 ≤ offset (f.sp+addr k) by omega))
  exact ⟨keep 232 rfl (by decide) (by decide) old.tree,keep 240 rfl (by decide) (by decide) old.parent,
    keep 248 rfl (by decide) (by decide) old.len⟩

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
