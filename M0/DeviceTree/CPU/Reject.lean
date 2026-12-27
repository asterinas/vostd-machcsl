import M0.DeviceTree.CPU.Cpu
import M0.Runtime.Allocation.Reject

/-! A failed hart may be present in a sparse tree. Check the bytes of its
status property and derive the compiled rejection path, including the
caller branch back to the child iterator. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open M0.Runtime.Allocation.Processors

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {start j : Nat}

def failedStatus (dt : File) (pos : Nat) : Bool :=
  pos+4 ≤ dt.size && Dtb.byte dt pos == 102 && Dtb.byte dt (pos+1) == 97 &&
    Dtb.byte dt (pos+2) == 105 && Dtb.byte dt (pos+3) == 108

theorem Files.failedStatus (f : Files i img m) (ok : Reloc.failedStatus dt start = true) :
    Usable.Fail i.config.ram (Node.blob pa dt :: m) (location pa start) := by
  simp only [Reloc.failedStatus,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨bound,head⟩,a⟩,isI⟩,l⟩ := ok
  have first := f.atByte (start := start) 0 (by omega) head
  rw [show Ascii.idx 0 = 0#64 from rfl,BitVec.add_zero] at first
  exact ⟨first,f.atByte (start := start) 1 (by omega) a,
    f.atByte (start := start) 2 (by omega) isI,f.atByte (start := start) 3 (by omega) l⟩

def rejectsCpu (img : Image) (dt : File) (j : Nat) : Bool :=
  (property img dt j Usable.statusKey 6 5).any (fun s => string dt s 3 && failedStatus dt s)

theorem Files.failInfo (f : Files i img m) (ok : rejectsCpu img dt j = true) :
    Nonempty (FailInfo i.config (Node.blob pa dt :: m) pa dt j) := by
  unfold rejectsCpu at ok
  cases status : property img dt j Usable.statusKey 6 5 with
  | none => rw [status] at ok; cases ok
  | some pos =>
    rw [status] at ok
    have yes : (string dt pos 3 && Reloc.failedStatus dt pos) = true := ok
    obtain ⟨txt,bad⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨req,_,nz⟩ := f.request status
    exact ⟨⟨f.reader,_,req,nz,f.value txt (by decide),f.failedStatus bad⟩⟩

theorem disjoint (img : Image) (dt : File) (j : Nat) :
    ¬ (acceptsCpu img dt j = true ∧ rejectsCpu img dt j = true) := by
  rintro ⟨yes,no⟩
  simp only [acceptsCpu,Bool.and_eq_true] at yes
  have status := yes.1.1.1.1
  unfold rejectsCpu at no
  cases prop : property img dt j Usable.statusKey 6 5 with
  | none => rw [prop] at no; cases no
  | some pos =>
    rw [prop] at status no
    simp only [Option.any,okay,failedStatus,Bool.and_eq_true,beq_iff_eq] at status no
    have x := status.2.1.1.1.2
    have y := no.2.1.1.1.2
    rw [x] at y
    contradiction

end M0.Runtime.Reloc
