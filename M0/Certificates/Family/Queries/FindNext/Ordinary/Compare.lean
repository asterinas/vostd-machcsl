import M0.Certificates.Family.Queries.FindNext.Ordinary.Head
import M0.Certificates.Family.Queries.ByteCompare.Proof

/-! Both calls to memcmp use the same two addresses. The second compares
the portion of the node name before '@', even when the first was skipped. -/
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

open ByteScan (preserve Storage)

def node (j : Nat) : ByteCompare.Input := ⟨.tree,j+4⟩
def queryKey (w : Window) : ByteCompare.Input := ⟨.image,w.key.path.toNat⟩
def response : ByteCompare.Result → PAddr
  | .equal _ => 0
  | .different _ x y => Allocation.Processors.Compare.delta x y

def difference (d : Data) (w : Window) (j : Nat) :=
  response (ByteCompare.search d (node j) (queryKey w) w.key.width.toNat)

structure CompareCall (s : Model) (w : Window) (j : Nat) (ra : PAddr) : Prop where
  returnAt : s.regs.get 1 = .lit ra
  left : s.regs.get 10 = .ptr (addr (j+4))
  right : s.regs.get 11 = .lit w.key.path
  count : s.regs.get 12 = .lit w.key.width

omit [Stack.Window] in
private theorem reads (d : Data) (u v : ByteCompare.Input) (n : Nat) :
    (ByteCompare.search d u v n).bytes n ≤ n := by
  induction n generalizing u v with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [ByteCompare.search]
    dsimp only
    split
    · change 1 ≤ n+1
      omega
    split
    · exact Nat.le_refl _
    have recurse := ih (u.atOffset 1) (v.atOffset 1)
    cases eq : ByteCompare.search d (u.atOffset 1) (v.atOffset 1) n <;> rw [eq] at recurse <;>
      simp only [ByteCompare.Result.bump,ByteCompare.Result.bytes] at * <;> omega

omit [Stack.Window] in
private theorem framed (h : CompareCall s w j a) :
    ByteCompare.frame s (node j) (queryKey w) w.key.width.toNat a = s := by
  cases s with
  | mk r xs =>
    have x : r 1 = .lit a := h.returnAt
    have y : r 10 = (node j).addr := h.left
    have z : r 11 = (queryKey w).addr := by
      simp only [queryKey,ByteCompare.Input.addr,Storage.address,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      exact h.right
    have u : r 12 = .lit (Ascii.idx w.key.width.toNat) := by
      simp only [Ascii.idx,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      exact h.count
    simp only [ByteCompare.frame,preserve x,preserve y,preserve z,preserve u]

theorem compare (h : CompareCall s w j a) (key : Basic d w mask) (live : Live s w j)
    (text : SkipEnter.Validate.Text mask d (j+4) size) (room : w.key.width.toNat ≤ size) :
    ∃ n t, Family.run mask d KA.memcmp s n = some (jumpPc (a+0),t) ∧ Live t w j ∧
      t.regs.get 10 = .lit (difference d w j) ∧ t.cells = s.cells := by
  let l := w.key.width.toNat
  have enough := text.inside
  have bound := reads d (node j) (queryKey w) l
  have path := ByteCompare.run (h:=mask) (d:=d) s (node j) (queryKey w) a
    (n:=l) w.key.width.isLt text.small (by change j+4+l ≤ d.size;unfold l;omega)
    key.inside (by
      intro i lo hi
      change j+4 ≤ i at lo
      change i < j+4+_ at hi
      change decide (mask.outside i 1) = true
      apply decide_eq_true
      have neq : i-(j+4) < size := by unfold l at *;omega
      have ok := text.free _ neq
      rwa [Nat.add_sub_of_le lo] at ok)
    (by
      intro i lo hi
      apply key.valid i lo
      change i < w.key.path.toNat + _ at hi
      unfold l at *
      omega)
  have go := ByteCompare.enter (pc:=KA.memcmp) (.inl rfl) path
  rw [framed h] at go
  refine ⟨_,_,go,?_⟩
  unfold difference
  dsimp only [l]
  cases ByteCompare.search d (node j) (queryKey w) w.key.width.toNat with
  | equal x =>
    simp only [ByteCompare.finish]
    split <;> exact ⟨⟨live.stack,live.out,live.cur,live.device,live.start⟩,rfl,rfl⟩
  | different i x y =>
    exact ⟨⟨live.stack,live.out,live.cur,live.device,live.start⟩,rfl,rfl⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
