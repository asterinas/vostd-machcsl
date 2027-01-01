import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Loop

/-! Initialization of the repeated delimiter word and both constants
loaded from the linked read-only image. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Validate (Text writeReg branch)
open ByteScan (Storage Loop Result search preserve)

set_option maxHeartbeats 5400000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j index n size k : Nat} {s t u : Model} {r σ : Regs} {cs : Cells}
  {p a : PAddr} {v : Value}


def biasVA := rv_addr% KA.snapshot
  [rv_pc% KA.memchrAligned [25],rv_pc% KA.memchrAligned [27]]

def start := rv_pc% KA.memchrAligned [20]
private def setupCode := rv_sites% KA.snapshot [start,vector]

open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

private theorem setup (h : Bound s r w j size index)
    (text : Text mask d (j+4) size) (full : index+16 ≤ size)
    (ro : Early.read d.ro (roOffset biasVA) 8 = bias) :
    ∃ t, Family.sites mask d start s setupCode = some (vector,t) ∧
      Bulk t r w j size index ∧ t.cells = s.cells := by
  cases s with
  | mk u xs =>
    let m : PAddr := 0x01010101
    let y : PAddr := (rv_pc% KA.memchrAligned [25])+0x1000
    let z : PAddr := (rv_pc% KA.memchrAligned [26])+0x1000
    let a := (u.set 15 (.lit 0x1010000)).set 15 (.lit m)
    let b := (a.set 16 (.lit 0x0101010100000000)).set 15 (.lit 0x0101010101010101)
    let c := ((b.set 15 (.lit repeated)).set 16 (.lit y)).set 17 (.lit z)
    let v := (c.set 16 (.lit bias)).set 17 (.lit Ascii.mask)
    have arg : b.get 10 = .lit 64 := h.target
    have multiplier : b.get 15 = .lit 0x0101010101010101 := rfl
    have loc : y + ((0x6ba#12).signExtend 64) = biasVA := by unfold y;decide +kernel
    have mloc : z + ((0x6a6#12).signExtend 64) = FdtKeys.mask := by unfold z;decide +kernel
    have read : fetch d xs .ld (.lit (y + ((0x6ba#12).signExtend 64))) = some (.lit bias) :=
      by rw [loc];exact SkipEnter.Validate.literal (p:=biasVA) ro
    have masks : fetch d xs .ld (.lit (z + ((0x6a6#12).signExtend 64))) = some (.lit Ascii.mask) :=
      by rw [mloc];exact SkipEnter.Validate.maskRead text (by omega)
    refine ⟨⟨v,xs⟩,?_,⟨⟨⟨⟨⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩,h.target,h.name,h.length⟩,h.used⟩,h.stop⟩,rfl,rfl,rfl⟩,rfl⟩
    unfold setupCode
    rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 15 0x1010000,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 15 0x1010101,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 0x0101010100000000,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 15 0x0101010101010101,
      alu (r:=b) 15 (.mul 10 15) (.lit repeated) (by rw [Regs.integer,arg,multiplier];kernel_rfl),
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 16 ((rv_pc% KA.memchrAligned [25])+0x1000),
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 17 ((rv_pc% KA.memchrAligned [26])+0x1000)]
    rw [SkipEnter.load (r:=c) (a:=y) 16 16 0x6ba (.lit bias) rfl read,
        SkipEnter.load (a:=z) 17 17 0x6a6 (.lit Ascii.mask) rfl masks]
    rfl

private theorem listed (pc : PAddr) (xs : List Site)
    (ok : (program.lookup pc).bind (·.sites) = some xs := by kernel_rfl) :
    Family.step mask d pc s = Family.sites mask d pc s xs := by
  unfold Family.step
  cases eq : program.lookup pc with
  | none => rw [eq] at ok;contradiction
  | some b =>
    rw [eq,Option.bind_some] at ok
    change b.sites.bind (Family.sites mask d pc s) = _
    rw [ok,Option.bind_some]

private theorem sameStep {q : PAddr}
    (same : Family.step mask d a s = Family.step mask d p t)
    (neq : p ≠ q) (run : Family.run mask d p t n = some (q,u)) :
    Family.run mask d a s n = some (q,u) := by
  cases n with
  | zero =>
    have eq : (p,t) = (q,u) := Option.some.inj run
    exact (neq (congrArg Prod.fst eq)).elim
  | succ n =>
    rw [Family.run,same]
    exact run

theorem startWide (h : Bound s r w j size index) (text : Text mask d (j+4) size)
    (full : index+16 ≤ size) (aligned : (addr (j+4) + addr index).toNat % 8 = 0)
    (free : Clear d j index) (ro : Early.read d.ro (roOffset biasVA) 8 = bias) :
    Complete mask d w r j size start s := by
  obtain ⟨t,init,live,cs⟩ := setup h text full ro
  obtain ⟨n,u,run,result,kept⟩ := scan live text full aligned free
  refine ⟨n,u,?_,result,kept.trans cs⟩
  have neq : vector ≠ atMarker (marker d j size) := by
    cases marker d j size with
    | some _ => exact (show vector ≠ (rv_pc% KA.splitNext [53]) from by decide +kernel)
    | none => exact (show vector ≠ (rv_pc% KA.splitNext [73]) from by decide +kernel)
  have same : Family.step mask d start s = Family.step mask d vector t := by
    rw [listed start (setupCode ++ body),listed vector body,ByteScan.appendSites,init,Option.bind_some]
  exact sameStep same neq run

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
