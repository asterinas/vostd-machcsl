import M0.Certificates.Family.Queries.ByteScan.Proof

/-! The NUL scan in Fdt::str_at_offset. The negative length counter and
cursor are symbolic. The proof accounts for the final NUL read, and
leaves the byte sequence to the subsequent UTF-8 validator. -/
namespace M0.Runtime.Reloc.Family.Queries.Property.Name
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt Pattern
open M0.Runtime.Node.Name (loop found)

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

variable [w : Stack.Window] {h : Mask} {d : Data}

def frame (s : Model) (j used total : Nat) (last : Value) : Model :=
  ByteScan.Loop.property.frame .tree s j used total last

/-- Each nonzero byte takes two basic blocks. Reading NUL takes one. -/
theorem run {dt : File} (text : d.text = Dtb.byte dt)
    (size : d.size = dt.size) (small : dt.size < 2^64)
    (s : Model) (last : Value) {j left used total : Nat} {key : Fdt.Name}
    (limit : used + left = total) (width : total < 2^64)
    (within : j + left ≤ dt.size) (name : Fdt.cstr dt j left = some key)
    (mask : ∀ k, j ≤ k → k ≤ j + key.length → h.outside k 1) :
    Family.run h d loop (frame s j used total last) (2*key.length+1) =
      some (found,frame s (j+key.length) (used+key.length) total (.lit 0)) := by
  have result : ByteScan.search d.text ByteScan.Loop.property.test j left =
      .hit key.length 0 := by
    rw [text]
    exact ByteScan.search_cstr name
  have positive : 0 < left := by cases left <;> first | contradiction | omega
  have path := ByteScan.run (h := h) (d := d) .property .tree s last limit positive width
    (by omega) (j := j) (by change j + left ≤ d.size; omega) (by
      rw [ByteScan.Storage.text,result]
      intro k lo hi
      simp only [ByteScan.Result.bytes] at hi
      exact decide_eq_true (mask k lo (by omega)))
  dsimp only at path
  rw [ByteScan.Storage.text,result] at path
  exact path

/-- Check precisely the observed prefix of the strings block, including
the terminator. The suffix may overlap the mask. -/
def scan (dt : File) (d : Data) (j left : Nat) (key : Fdt.Name)
    (text : d.text = Dtb.byte dt := by rfl) (size : d.size = dt.size := by rfl)
    (m : Mask := scanMask dt) :
    Plan dt d (2*key.length+1) m where
  apply c :=
    let s := {c.model with regs := c.model.regs.set 11 (.ptr (BitVec.ofNat 64 j))}
    if ISA.same c (Cut.freeze loop (frame s j 0 left (c.model.regs 14))) &&
        decide (dt.size < 2^64 ∧ j + left ≤ dt.size ∧ Fdt.cstr dt j left = some key ∧
          m.outside j (key.length+1))
    then some (Cut.freeze found (frame s (j+key.length) key.length left (.lit 0)))
    else none
  sound := by
    intro c t eq
    dsimp only at eq
    split at eq <;> try contradiction
    rename_i ok
    obtain ⟨start,good⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨small,within,name,mask⟩ := of_decide_eq_true good
    let s := {c.model with regs := c.model.regs.set 11 (.ptr (BitVec.ofNat 64 j))}
    have run := run (d := d) (h := m) text size small s (c.model.regs 14)
      (used := 0) (total := left) (Nat.zero_add _) (by omega) within name (by
        intro k lower upper
        have sub := Mask.sub mask (j := k-j) (by omega)
        rwa [Nat.add_sub_of_le lower] at sub)
    rw [Nat.zero_add] at run
    cases eq
    refine (congrArg (fun u => Family.advance m d u _) (ISA.same_eq start)).trans ?_
    unfold Family.advance
    rw [Cut.thaw]
    change (Family.run _ _ loop _ _).map _ = _
    rw [run]; rfl

/-- Read the argument supplied by the caller. The four prologue blocks
check the actual Fdt slice and establish the loop register values. -/
def lookup (dt : File) (d : Data) (key : Fdt.Name)
    (text : d.text = Dtb.byte dt := by rfl) (size : d.size = dt.size := by rfl)
    (m : Mask := scanMask dt) :
    Plan dt d (4 + (2*key.length+1)) m where
  apply c := do
    guard (c.pc == Header.resume)
    let off ← (c.model.regs.get 11).literal
    let q ← Family.advance m d c 4
    (scan dt d (Fdt.word dt 12 + off.toNat) (Fdt.word dt 32 - off.toNat) key text size m).apply q
  sound := by
    intro c t eq
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨off,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨q,run,eq⟩ := Option.bind_eq_some_iff.mp eq
    rw [advance_split,run,Option.bind_some]
    exact (scan dt d (Fdt.word dt 12 + off.toNat) (Fdt.word dt 32 - off.toNat) key text size m).sound eq

/-- From the property header to the first NUL, before UTF-8 validation. -/
def throughNul (dt : File) (d : Data) (key : Fdt.Name)
    (text : d.text = Dtb.byte dt := by rfl) (size : d.size = dt.size := by rfl)
    (m : Mask := scanMask dt) :=
  (Property.plan dt d text size m).seq (lookup dt d key text size m)

end M0.Runtime.Reloc.Family.Queries.Property.Name
