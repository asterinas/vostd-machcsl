import M0.Runtime.Kspace.Table.Cursor.Dfs.Decode.Spec
import M0.Runtime.Metadata.Steps

/-! A representable aligned physical page decodes to a 64-byte
descriptor index. The mask loaded from the caller's stack removes
the low flag bits without truncating the descriptor index. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Decode
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open PadIntegral (move literal branch)
variable {b : BootConfig} {s : State} {parent child : PAddr} {l : BitVec 8}

theorem offset (h : Encode.Fits child) :
    (Encode.encoded child 0 >>> 4) &&& mask = child >>> 6 := by
  have top := h.top
  have al := h.aligned
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,h.encoded]
  have lo := Nat.and_mod_two_pow (a := (child.toNat / 4 + 1) / 2^4) (b := mask.toNat) (n := 6)
  have hi := Nat.and_div_two_pow (a := (child.toNat / 4 + 1) / 2^4) (b := mask.toNat) (n := 6)
  rw [show mask.toNat % 2^6 = 0 by decide,Nat.and_zero] at lo
  rw [show mask.toNat / 2^6 = 2^44 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega)] at hi
  omega

def observed (s : State) (l : BitVec 8) := s.set 11 (l.setWidth 64)
def accepted (s : State) (l : BitVec 8) := (observed s l).set 12 1

theorem testRun (s : State) (ne : l ≠ 1) :
    Early.run testPC (observed s l) test imageBank = some (bodyPC,accepted s l) := by
  have cmp : bcond .BEQ (l.setWidth 64) 1 = false :=
    (by decide +kernel : ∀ k : BitVec 8, k ≠ 1 → bcond .BEQ (k.setWidth 64) 1 = false) l ne
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [literal 1,branch (dest := Read.skipPC) false (by decide +kernel)
    (by exact cmp) (by kernel_rfl)]
  rfl

def result (s : State) (child : PAddr) (l : BitVec 8) :=
  let t := ((accepted s l).set 10 (Encode.encoded child 0 >>> 4)).set 11 mask
  let t := (t.set 10 (child >>> 6)).set 10 (Slot.va child 0)
  (t.set 11 (s.regs.get 19)).set 12 (s.regs.get 18)

theorem bodyRun (h : Ready b s parent child) (l : BitVec 8) :
    Early.run bodyPC (accepted s l) body imageBank = some (exitPC,result s child l) := by
  have pos : (child >>> 6) + s.regs.get 27 = Slot.va child 0 := by
    rw [h.bias,Slot.va,show BitVec.ofNat 64 (8*0) = 0#64 from rfl,BitVec.add_zero]
  apply Instruction.link (ops := rv_ops% body) (by kernel_rfl)
  erw [Segment.shr (Encode.encoded child 0 >>> 4)
      (by change s.regs.get 10 >>> 4 = _; rw [h.pte]),
    PadIntegral.load (op := .ld) (x := mask) h.maskAt,
    Segment.mask (child >>> 6) (by exact offset h.fits),Segment.add (Slot.va child 0) (by exact pos),
    move (s.regs.get 19),move (s.regs.get 18)]
  rfl

theorem post (s : State) (child : PAddr) (l : BitVec 8) : Post s (result s child l) child := by
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c⟩ := hk
  simp only [result,accepted,observed,State.set,RegMap.get,RegMap.set,ite_eq_right a,
    ite_eq_right b,ite_eq_right c]

end M0.Runtime.Kspace.Table.Cursor.Dfs.Decode
