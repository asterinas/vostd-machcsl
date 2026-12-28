import M0.Runtime.Early.EarlyCheck

/-! Read-only loads shared by early-boot routines and the allocator. -/
namespace M0.Runtime
open MachCSL M0.Bare M0.Mapped M0.Early

namespace Report

/-- A little-endian word that can be borrowed and restored without
changing the enclosing span or the other resources. -/
def Word (m : Memory) (a : PAddr) (n : Nat) (x : BitVec (8*n)) : Prop :=
  Early.access a n none m = some (x,m)

end Report

namespace Allocation
open Report

theorem load {r : RegMap} {m : Memory} {va a : PAddr} {bank : RamBank} {pc npc : PAddr}
    {op : Load} {d rs : Reg} {k : BitVec 12} {v : BitVec (8*op.width)}
    (addr : r.get rs + BitVec.signExtend 64 k = va)
    (physical : Early.physical va = a) (ok : legal va op.width bank = true)
    (h : Word m a op.width v) (reg : d ≠ 0) :
    Act.run pc npc ⟨r,m⟩ (.load op d rs k) bank =
      some (npc, ⟨r.set d (op.extend v),m⟩) := by
  unfold Word at h
  simp only [Act.run, Load.run, withWord_eq, applyWord_eq, addr, physical, ok,
    show (d != 0#5) = true from bne_iff_ne.mpr reg, Bool.true_and, ite_true, h, Option.map_some]

end Allocation
end M0.Runtime
