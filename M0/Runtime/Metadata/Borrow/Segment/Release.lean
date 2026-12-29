import M0.Runtime.Metadata.Borrow.Segment.Steps

/-! Release a byte lock reached from an arbitrary base register.
The caller supplies the effective address, including the offset. -/
namespace M0.Runtime.Metadata.Borrow.Segment
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)

def releaseOps (p : PAddr) (base : Reg) (off : BitVec 12) : List Instruction :=
  [⟨p,p+4,.core (.fence 0 3 1 0 0)⟩,⟨p+4,p+8,.store .sb base 0 off⟩]

theorem unlockAt {base : Reg} {off : BitVec 12} {r : RegMap} {m : Memory}
    {va : PAddr} {bank : RamBank} (p : PAddr)
    (ok : legal va 1 bank = true) (hit : Has m (physical va) 1)
    (addr : r.get base + off.signExtend 64 = va) (rest : List Instruction) :
    execute bank p ⟨r,m⟩ (releaseOps p base off ++ rest) =
      execute bank (p+8) ⟨r,put (physical va) 1 0 m⟩ rest := by
  rw [releaseOps,List.cons_append,List.cons_append,List.nil_append,execute,ite_eq_left rfl]
  change execute bank (p+4) ⟨r,m⟩ (⟨p+4,p+8,.store .sb base 0 off⟩ :: rest) = _
  exact Segment.store (op := .sb) ok hit 0 addr

end M0.Runtime.Metadata.Borrow.Segment
