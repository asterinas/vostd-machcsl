import M0.Certificates.Family.Queries.FindNext.Ordinary.Spec

/-! Register-only operations used around both byte comparisons. -/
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

open Allocation.Processors.Compare (narrowed)

theorem alu {i : Site} {tail : List Site} {pc : PAddr}
    (rd : BitVec 5) (op : IntegerOp) (x : Value)
    (effect : r.integer op = some x := by rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .alu rd op := by kernel_rfl)
    (nz : rd ≠ 0 := by decide +kernel) :
    Family.sites mask d pc ⟨r,xs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd x,xs⟩ tail := by
  have free : permits mask ⟨r,xs⟩ i.act = true := by rw [kind];rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  simp only [act,effect,ite_eq_right (show rd ≠ 0#5 from nz),Option.bind_some,Option.map_some]

omit [Stack.Window] in
theorem sext (h : r.get 10 = .lit p) :
    r.integer (.addiw 10 0) = some (.lit (narrowed p)) := by
  rw [Regs.integer,h,Value.unary]
  change some (Value.lit (narrowed (p+0))) = _
  rw [show p+0 = p from BitVec.add_zero p]

omit [Stack.Window] in
theorem wordEq (x : PAddr) : addr x.toNat = x := by
  simp only [addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]

omit [Stack.Window] in
theorem natEq (h : n < 2^64) : (addr n).toNat = n := by
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
