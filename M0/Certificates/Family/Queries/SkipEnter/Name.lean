import M0.Certificates.Family.Queries.SkipEnter.Prepare
import M0.Certificates.Family.Queries.Cost

/-! Reuse the verified search loop with the C string selected by the
structure parser. The mask applies only through the first NUL. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len : Nat}

open ByteScan (Loop)
variable {key : Fdt.Name}

structure Name (dt : File) (mask : Mask) (j len : Nat) (key : Fdt.Name) : Prop where
  within : j+len ≤ dt.size
  positive : 0 < len
  cstr : Fdt.cstr dt j len = some key
  free : ∀ k, j ≤ k → k < j+(key.length+1) → mask.outside k 1

structure Found (s : Model) (sp cur : PAddr) (caller : Value) (j len size : Nat) : Prop
    extends Parent s sp cur caller where
  pos : s.regs.get 18 = .ptr (addr j)
  left : s.regs.get 19 = .lit (addr len)
  count : s.regs.get 11 = .lit (Node.Name.count size)

theorem scan (src : Source d dt) (h : Parent s sp cur caller)
    (x : s.regs.get 10 = .lit (addr (len+4))) (y : s.regs.get 18 = .ptr (addr j))
    (name : Name dt mask (j+4) len key) :
    ∃ t, Family.run mask d beforeName s (2+(2*key.length+1)) = some (Loop.skip.hit,t) ∧
      Found t sp cur caller (j+4) len key.length ∧ High s.regs t.regs ∧ t.cells = s.cells := by
  have small := src.small
  have inside := name.within
  have width : len < 2^64 := by omega
  obtain ⟨u,pre,parent,pos,left,high⟩ := prepare (mask := mask) (d := d) h x y name.positive width
  have found : ByteScan.search (ByteScan.Storage.tree.text d) Loop.skip.test (j+4) len =
      .hit key.length 0 := by
    change ByteScan.search d.text Loop.property.test _ _ = _
    rw [src.text]
    exact ByteScan.search_cstr name.cstr
  have body := ByteScan.run (d := d) (h := mask) Loop.skip .tree ⟨u,s.cells⟩ (u.get 13)
    (j := j+4) (left := len) (used := 0) (total := len) (Nat.zero_add _)
    name.positive width (by rw [src.size]; exact small)
    (by change _ ≤ d.size;rw [src.size];exact inside) (by
      rw [found]
      intro k lo hi
      exact decide_eq_true (name.free k lo hi))
  dsimp only at body
  rw [found] at body
  rw [run_split,pre,Option.bind_some]
  refine ⟨_,body,⟨⟨parent.stack,parent.cursor,parent.arg⟩,pos,left,?_⟩,high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  change Value.lit (Node.Name.count (0+key.length)) = _
  rw [Nat.zero_add]

end M0.Runtime.Reloc.Family.Queries.SkipEnter
