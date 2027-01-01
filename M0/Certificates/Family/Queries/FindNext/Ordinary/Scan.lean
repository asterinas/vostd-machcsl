import M0.Certificates.Family.Queries.FindNext.Ordinary.Spec

/-! Scan the actual child name once from the machine's current cursor.
The token position, length, contents and parent limit may all vary. -/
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

open ByteScan (Loop Result Storage preserve)

private theorem entry (h : Start s w j len) (enough : 4 ≤ len) :
    (Loop.child 0).frame .tree s (j+4) 0 (len-4) (s.regs 15) = s := by
  have eq : (0 : PAddr) + BitVec.ofNat 64 (len-4) + 4 = addr len := by
    rw [show ∀ x : PAddr, 0+x = x from fun x => BitVec.zero_add x]
    exact (SkipTail.add4 (j:=len-4)).trans (by rw [Nat.sub_add_cancel enough])
  cases s with
  | mk r cs =>
    change Model.mk (((((r.set 23 (.lit (0 + BitVec.ofNat 64 (len-4) + 4))).set 25 (.lit 0)).set 12
      (.lit 0)).set 14 (.ptr (addr (j+4)))).set 15 (r 15)) cs = _
    rw [eq,preserve (show r 23 = _ from h.total),preserve (show r 25 = _ from h.pad),
      preserve (show r 12 = _ from h.count),preserve (show r 14 = _ from h.iter),preserve rfl]

theorem scan (src : SkipTail.Source d dt) (label : SkipReturn.Label dt mask j limit name)
    (room : SkipReturn.body j name + 4 ≤ limit) (size : limit ≤ dt.size)
    (h : Start s w j (limit-j)) :
    ∃ t, Family.run mask d (rv_pc% KA.nodeFind [77]) s (2*name.length+1) =
      some (rv_pc% KA.nodeFind [97],t) ∧ Scanned t w j (limit-j) name.length ∧ t.cells = s.cells := by
  have space := room
  unfold SkipReturn.body Fdt.align4 at space
  have small := src.small
  let left := limit-j-4
  have ans : ByteScan.search (Storage.tree.text d) (Loop.child 0).test (j+4) left =
      .hit name.length 0 := by
    change ByteScan.search d.text Loop.property.test (j+4) (limit-j-4) = _
    rw [src.text,Nat.sub_sub]
    exact ByteScan.search_cstr label.cstr
  have run := ByteScan.run (h:=mask) (d:=d) (j:=j+4) (Loop.child 0) .tree s (s.regs 15)
    (Nat.zero_add left) (by unfold left;omega) (by unfold left;omega)
    (by rw [src.size];exact small) (by change _ ≤ d.size;rw [src.size];unfold left;omega)
    (by
      rw [ans]
      intro i lo hi
      change decide (mask.outside i 1) = true
      apply decide_eq_true
      exact (label.name room size).free i lo hi)
  dsimp only at run
  rw [ans,entry h (by omega)] at run
  let t := (Loop.child 0).frame .tree s (j+4+name.length) (0+name.length) left (.lit 0)
  have sum : (0:PAddr) + addr left + 4 = addr (limit-j) := by
    rw [show ∀ x : PAddr, 0+x = x from fun x => BitVec.zero_add x,SkipTail.add4]
    exact congrArg addr (by unfold left;omega)
  refine ⟨t,run,⟨⟨⟨h.stack,h.out,h.cur,h.device,h.start⟩,
    congrArg Value.lit sum,rfl,h.len1,h.len2,h.saved⟩,h.path,h.width,?_,h.name⟩,rfl⟩
  change Value.lit (-addr (0+name.length)) = _
  rw [Nat.zero_add]

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
