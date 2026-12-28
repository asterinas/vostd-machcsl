import M0.DeviceTree.Parser.Bytes
import M0.DeviceTree.ISA.Lookup

/-! Sufficient checks for the accepted status and MMU comparison paths.
The latter looks for the first mismatch with the linked no-MMU key. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

open M0.Runtime.Allocation.Processors

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {start n : Nat}

def okay (dt : File) (pos : Nat) : Bool :=
  pos+4 ≤ dt.size && Dtb.byte dt pos == 111 && Dtb.byte dt (pos+1) == 107 &&
    Dtb.byte dt (pos+2) == 97 && Dtb.byte dt (pos+3) == 121

theorem Files.okay (f : Files i img m) (ok : Reloc.okay dt start = true) :
    Usable.Okay i.config.ram (Node.blob pa dt :: m) (location pa start) := by
  simp only [Reloc.okay,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨bound,o⟩,k⟩,a⟩,y⟩ := ok
  have l := f.atByte (start := start) 0 (by omega) o
  rw [show Ascii.idx 0 = 0#64 from rfl,BitVec.add_zero] at l
  exact ⟨l,f.atByte (start := start) 1 (by omega) k,f.atByte (start := start) 2 (by omega) a,
    f.atByte (start := start) 3 (by omega) y⟩

theorem diffBytes {a q : PAddr} {b : BootConfig} {n : Nat}
    (pre : Lookup.Equal b m a q n)
    (left : Byte b m (a+Ascii.idx n) 115) (right : Byte b m (q+Ascii.idx n) 110) :
    Usable.Diff b m a q n := by
  induction n generalizing a q with
  | zero =>
    simp [Ascii.idx] at left right
    exact ⟨left,right⟩
  | succ n ih =>
    obtain ⟨same,pre⟩ := pre
    have shift (v : PAddr) : v + 1 + Ascii.idx n = v + Ascii.idx (n+1) := by
      rw [Nat.add_comm n 1,Ascii.idx,Ascii.idx,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    exact ⟨same,ih pre (by rw [shift]; exact left) (by rw [shift]; exact right)⟩

def translated (img : Image) (dt : File) (pos : Nat) : Bool :=
  pos+6 < dt.size && equalKey img dt pos Usable.noneKey 6 &&
    Dtb.byte dt (pos+6) == 115 && keyByte img (Usable.noneKey+Ascii.idx 6) 110

theorem Files.diff (f : Files i img m) (ok : translated img dt start = true) (st : Bytes) :
    Usable.Diff i.config (Node.Cpus.memory st (Node.blob pa dt :: m)) (location pa start)
      Usable.noneKey 6 := by
  simp only [translated,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨fits,pre⟩,d⟩,key⟩ := ok
  have left := f.data (start := start) st 6 fits
  rw [d] at left
  exact diffBytes (f.equal (by omega) pre st) left (f.byte key st)

def property (img : Image) (dt : File) (j : Nat) (q : PAddr) (n len : Nat) : Option Nat := do
  let pos ← findKey img dt q n j (Fdt.word dt 36 / 4)
  let start := Isa.dataPos dt pos
  if Node.Property.count dt pos = len ∧ start+len ≤ dt.size then some start else none

theorem Files.request (f : Files i img m) {j len : Nat} {q : PAddr}
    (hit : property img dt j q n len = some start) :
    Lookup.Request i.config (Node.blob pa dt :: m) pa dt j q (Ascii.idx n) (location pa start) len ∧
    start+len ≤ dt.size ∧ location pa start ≠ 0 := by
  obtain ⟨pos,index,h⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i ok
  cases h
  obtain ⟨key,search,_⟩ := f.search index
  exact ⟨⟨pos,key,search,rfl,ok.1⟩,ok.2,f.nonzero (Nat.le_trans (Nat.le_add_right _ _) ok.2)⟩

end M0.Runtime.Reloc
