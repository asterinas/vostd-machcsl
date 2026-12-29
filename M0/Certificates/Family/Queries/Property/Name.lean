import M0.Code.Advance
import M0.Certificates.Family.Queries.Property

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
  {s with regs := s.regs |>.set 10 (.lit (Node.Name.count total))
    |>.set 12 (.lit (Node.Name.count used)) |>.set 13 (.ptr (BitVec.ofNat 64 j)) |>.set 14 last}

private theorem load (s : Model) (j used total : Nat) (last : Value)
    (mask : h.outside j 1) (room : j < d.size) (small : d.size < 2^64) :
    Family.step h d loop (frame s j used total last) =
      some (if d.text j = 0 then found else Node.Name.step,
        frame s j used total (.lit ((d.text j).setWidth 64))) := by
  let a := BitVec.ofNat 64 j + (0 : PAddr)
  have off : a.toNat = j := by simp [a]; omega
  have allow : decide (h.outside a.toNat 1) = true := decide_eq_true (by rw [off]; exact mask)
  have fetchByte : fetch d s.cells .lbu (.ptr a) = some (.lit ((d.text j).setWidth 64)) := by
    have hit : readable d a 1 = true := by simp [readable,off]; omega
    rw [fetch,ite_eq_left (by exact hit)]
    change some (Value.lit (BitVec.setWidth 64 (Early.read d.text a.toNat 1))) = _
    rw [off]
    simp [Early.read]
  let r := frame s j used total last
  have eq : Family.step h d loop r =
      if loop = loop ∧ decide (h.outside a.toNat 1) = true then
        ((fetch d s.cells .lbu (.ptr a)).bind fun x =>
          some ((rv_next% loop [1]),Model.mk (r.regs.set 14 x) s.cells)).bind fun q =>
            Family.sites h d q.1 q.2 ((Blocks.strAtOffset_at17.sites.getD []).drop 1)
      else none := by dsimp +zetaDelta only; kernel_rfl
  rw [eq,ite_eq_left ⟨rfl,allow⟩,fetchByte,Option.bind_some,Option.bind_some]
  have branch : Family.sites h d (rv_next% loop [1])
      ⟨r.regs.set 14 (.lit ((d.text j).setWidth 64)),s.cells⟩ ((Blocks.strAtOffset_at17.sites.getD []).drop 1) =
      some (if ((d.text j).setWidth 64 == (0 : PAddr)) then found else Node.Name.step,
        Model.mk (r.regs.set 14 (.lit ((d.text j).setWidth 64))) s.cells) := by kernel_rfl
  rw [branch]
  have zero : ((d.text j).setWidth 64 == (0 : PAddr)) = true ↔ d.text j = 0 := by
    simp only [beq_iff_eq]
    constructor
    · intro e
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat e
      simp at this ⊢
      omega
    · intro e; rw [e]; rfl
  simp only [zero]
  congr 3
  funext x
  by_cases hit : x = 14#5 <;> simp [r,frame,Regs.set,hit]

private theorem append (h : Mask) (d : Data) (pc : PAddr) (s : Model) (xs ys : List Site) :
    Family.sites h d pc s (xs ++ ys) =
      (Family.sites h d pc s xs).bind fun q => Family.sites h d q.1 q.2 ys := by
  induction xs generalizing pc s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,Family.sites,Family.sites]
    split <;> simp only [Option.bind_assoc,ih,Option.bind_none]

private theorem tick (s : Model) (h : Mask) (d : Data)
    (j used total : Nat) (last : Value) (room : used + 1 < total) (small : total < 2^64) :
    Family.step h d Node.Name.step (frame s j used total last) =
      some (loop, frame s (j+1) (used+1) total last) := by
  let r := (frame s j used total last).regs
  let n := Node.Name.count used + (-1)
  let p := BitVec.ofNat 64 j + (1 : PAddr)
  let es := [Effect.core 12 (.lit n),Effect.core 13 (.ptr p)]
  let xs := Blocks.strAtOffset_at19.sites.getD []
  let u := frame s j used total last
  have adds : Family.sites h d Node.Name.step u (xs.take 2) =
      some ((rv_next% Node.Name.step [2]),output u es) := by
    apply observed (es := es)
    · dsimp +zetaDelta only; kernel_rfl
    · rfl
  have atPC (v : Model) : Family.step h d Node.Name.step v = Family.sites h d Node.Name.step v xs := by
    dsimp +zetaDelta only; kernel_rfl
  rw [atPC,← List.take_append_drop 2 xs,append,adds,Option.bind_some]
  let t := Model.mk ((r.set 12 (.lit n)).set 13 (.ptr p)) s.cells
  have branch : Family.sites h d (rv_next% Node.Name.step [2]) t ((Blocks.strAtOffset_at19.sites.getD []).drop 2) =
      some (if Node.Name.count total != n then loop else (rv_next% Node.Name.step [3]),t) := by
    dsimp +zetaDelta only
    kernel_rfl
  change Family.sites h d (rv_next% Node.Name.step [2]) t _ = _
  have decr : n = Node.Name.count (used+1) := by
    simp only [n,Node.Name.count,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg]
    rfl
  have take : (Node.Name.count total != n) = true := by
    rw [decr,bne_iff_ne]
    intro e
    have := congrArg (fun x : PAddr => (-x).toNat) e
    simp [Node.Name.count] at this
    omega
  rw [branch,ite_eq_left take]
  change some (loop,Model.mk ((r.set 12 (.lit n)).set 13 (.ptr p)) s.cells) = _
  rw [decr]
  apply congrArg (fun r : Regs => some (loop,Model.mk r s.cells))
  funext x
  by_cases a : x = 12#5
  · simp [a,Regs.set]
  by_cases b : x = 13#5
  · simp [b,Regs.set,p,BitVec.ofNat_add]
  simp [a,b,frame,Regs.set,r]

/-- Each nonzero byte takes two basic blocks. Reading NUL takes one. -/
theorem run {dt : File} (text : d.text = Dtb.byte dt)
    (size : d.size = dt.size) (small : dt.size < 2^64)
    (s : Model) (last : Value) {j left used total : Nat} {key : Fdt.Name}
    (limit : used + left = total) (width : total < 2^64)
    (within : j + left ≤ dt.size) (name : Fdt.cstr dt j left = some key)
    (mask : ∀ k, j ≤ k → k ≤ j + key.length → h.outside k 1) :
    Family.run h d loop (frame s j used total last) (2*key.length+1) =
      some (found,frame s (j+key.length) (used+key.length) total (.lit 0)) := by
  induction left generalizing j used last key with
  | zero => contradiction
  | succ n ih =>
    have get := load (d := d) s j used total last (mask j (by omega) (by omega))
      (by omega) (by omega)
    rw [Fdt.cstr] at name
    dsimp only at name
    have byte : (d.text j).toNat = dt.byte j := by
      rw [text,Dtb.byte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      unfold Binary.File.byte
      split
      · exact Nat.mod_lt _ (by decide)
      decide
    split at name
    · rename_i e
      cases name
      have z : d.text j = 0 := BitVec.eq_of_toNat_eq (byte.trans (beq_iff_eq.mp e))
      rw [z,ite_eq_left rfl] at get
      exact (show Family.run h d loop (frame s j used total last) 1 = _ by
        rw [Family.run,get,Option.bind_some]; rfl)
    · rename_i e
      obtain ⟨tail,rest,rfl⟩ := Option.map_eq_some_iff.mp name
      have nz : d.text j ≠ 0 := by
        intro eq
        rw [eq] at byte
        exact e (beq_iff_eq.mpr byte.symm)
      rw [ite_eq_right nz] at get
      have room : 0 < n := by
        cases n
        · contradiction
        omega
      have step := tick s h d j used total (.lit ((d.text j).setWidth 64)) (by omega) width
      have done := ih (.lit ((d.text j).setWidth 64)) (j := j+1) (used := used+1)
        (by omega) (by omega) rest (fun k l r => mask k (by omega) (by simp; omega))
      rw [List.length_cons,show 2*(tail.length+1)+1 = 2*tail.length+1+1+1 by omega,
        Family.run,get,Option.bind_some,Family.run,step,Option.bind_some,
        show j+(tail.length+1) = j+1+tail.length by omega,
        show used+(tail.length+1) = used+1+tail.length by omega]
      exact done

/-- Check precisely the observed prefix of the strings block, including
the terminator. The suffix may overlap the mask. -/
def scan (dt : File) (d : Data) (j left : Nat) (key : Fdt.Name)
    (text : d.text = Dtb.byte dt := by rfl) (size : d.size = dt.size := by rfl) :
    Plan dt d (2*key.length+1) where
  apply c :=
    let s := {c.model with regs := c.model.regs.set 11 (.ptr (BitVec.ofNat 64 j))}
    if ISA.same c (Cut.freeze loop (frame s j 0 left (c.model.regs 14))) &&
        decide (dt.size < 2^64 ∧ j + left ≤ dt.size ∧ Fdt.cstr dt j left = some key ∧
          (scanMask dt).outside j (key.length+1))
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
    have run := run (d := d) (h := scanMask dt) text size small s (c.model.regs 14)
      (used := 0) (total := left) (Nat.zero_add _) (by omega) within name (by
        intro k lower upper
        have sub := Mask.sub mask (j := k-j) (by omega)
        rwa [Nat.add_sub_of_le lower] at sub)
    rw [Nat.zero_add] at run
    cases eq
    refine (congrArg (fun u => Family.advance (scanMask dt) d u _) (ISA.same_eq start)).trans ?_
    unfold Family.advance
    rw [Cut.thaw]
    change (Family.run _ _ loop _ _).map _ = _
    rw [run]; rfl

/-- Read the argument supplied by the caller. The four prologue blocks
check the actual Fdt slice and establish the loop register values. -/
def lookup (dt : File) (d : Data) (key : Fdt.Name)
    (text : d.text = Dtb.byte dt := by rfl) (size : d.size = dt.size := by rfl) :
    Plan dt d (4 + (2*key.length+1)) where
  apply c := do
    guard (c.pc == Header.resume)
    let off ← (c.model.regs.get 11).literal
    let q ← Family.advance (scanMask dt) d c 4
    (scan dt d (Fdt.word dt 12 + off.toNat) (Fdt.word dt 32 - off.toNat) key text size).apply q
  sound := by
    intro c t eq
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨off,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨q,run,eq⟩ := Option.bind_eq_some_iff.mp eq
    rw [advance_split,run,Option.bind_some]
    exact (scan dt d (Fdt.word dt 12 + off.toNat) (Fdt.word dt 32 - off.toNat) key text size).sound eq

/-- From the property header to the first NUL, before UTF-8 validation. -/
def throughNul (dt : File) (d : Data) (key : Fdt.Name)
    (text : d.text = Dtb.byte dt := by rfl) (size : d.size = dt.size := by rfl) :=
  (Property.plan dt d text size).seq (lookup dt d key text size)

end M0.Runtime.Reloc.Family.Queries.Property.Name
