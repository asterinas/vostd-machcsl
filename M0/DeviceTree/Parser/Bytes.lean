import M0.DeviceTree.Parser.Search
import M0.Runtime.Allocation.CountNode

/-! Extract byte and ASCII string facts from checked slices of an
arbitrarily placed device tree. Nothing depends on physical hart IDs. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

open M0.Runtime.Allocation.Processors

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {start n : Nat}

theorem loc_add (pa : PAddr) (start k : Nat) :
    location pa start + Ascii.idx k = location pa (start+k) := by
  rw [location,location,Ascii.idx,BitVec.ofNat_add,BitVec.add_assoc]

theorem Files.nonzero (f : Files i img m) (lim : start ≤ dt.size) : location pa start ≠ 0 := by
  intro eq
  have h := located f.mapped lim
  rw [eq] at h
  change 0 = _ at h
  omega

theorem Files.data (f : Files i img m) (st : Bytes) (k : Nat) (lim : start+k < dt.size) :
    Byte i.config (Node.Cpus.memory st (Node.blob pa dt :: m))
      (location pa start + Ascii.idx k) (Dtb.byte dt (start+k)) := by
  rw [loc_add]
  have h := f.reader.file st _ lim
  exact ⟨h.1,h.2⟩

theorem Files.atByte (f : Files i img m) (k : Nat) (lim : start+k < dt.size) {x : BitVec 8}
    (value : Dtb.byte dt (start+k) = x) (st : Bytes) :
    Node.ByteAt i.config.ram st (Node.blob pa dt :: m) (location pa start + Ascii.idx k) x := by
  rw [← value,loc_add]
  exact f.reader.file st _ lim

def string (dt : File) (start n : Nat) : Bool :=
  start+n ≤ dt.size &&
    (List.range n).all (fun j => (Dtb.byte dt (start+j)).toNat < 128)

theorem byteNat (dt : File) (j : Nat) : (Dtb.byte dt j).toNat = dt.byte j := by
  have small : dt.byte j < 256 := by
    unfold MachCSL.Binary.File.byte
    split
    · exact Nat.mod_lt _ (by decide)
    decide
  simp [Dtb.byte,Nat.mod_eq_of_lt small]

private theorem Files.trim (f : Files i img m) (fits : start+n ≤ dt.size)
    (ascii : ∀ j < n, (Dtb.byte dt (start+j)).toNat < 128) :
    AsStr.Trim i.config.ram (Node.blob pa dt :: m) (location pa start) n
      (Fdt.propertyText dt start n).length := by
  induction n with
  | zero => exact .empty
  | succ n ih =>
    by_cases h : dt.byte (start+n) = 0
    · rw [Fdt.propertyText_zero h]
      exact .zero (ih (by omega) (fun j hj => ascii _ (by omega)))
        (f.atByte n (by omega) (by rw [Dtb.byte,h]; rfl))
    rw [Fdt.propertyText_last h]
    refine .last (f.atByte n (by omega) rfl) (ascii n (by omega)) ?_
    intro bad
    exact h ((byteNat _ _).symm.trans (congrArg BitVec.toNat bad))

theorem Files.value (f : Files i img m) (ok : string dt start n = true)
    (wide : 16 ≤ n → read (roBytes img) Ascii.maskOffset 8 = Ascii.mask) :
    AsStr.Value i.config.ram (Node.blob pa dt :: m) (location pa start) n
      (Fdt.propertyText dt start n).length := by
  simp only [string,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨fits,ascii⟩ := ok
  have text := Ascii.textFile i (Nat.le_of_lt f.above) f.mapped m start n fits ascii (by
    intro long st
    obtain ⟨rest,rfl⟩ := f.published
    exact Ascii.maskRead f.inside (Nat.le_of_lt f.above) st (roBytes img)
      (⟨Rust.PostFdt.globalPA,56,Find.raw pa dt⟩ :: rest) (wide long))
  exact ⟨text,f.trim fits ascii⟩

def cpuBytes (dt : File) (pos : Nat) : Bool :=
  pos+3 ≤ dt.size && Dtb.byte dt pos == 99 && Dtb.byte dt (pos+1) == 112 &&
    Dtb.byte dt (pos+2) == 117

def cpuKey (img : Image) : Bool :=
  keyByte img key 99 && keyByte img (key+1) 112 && keyByte img (key+2) 117

theorem Files.cpu (f : Files i img m) (ok : cpuBytes dt start = true) (st : Bytes) :
    Cpu i.config (Node.Cpus.memory st (Node.blob pa dt :: m)) (location pa start) := by
  simp only [cpuBytes,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨bound,c⟩,p⟩,u⟩ := ok
  have a := f.data (start := start) st 0 (by omega)
  have b := f.data (start := start) st 1 (by omega)
  have d := f.data (start := start) st 2 (by omega)
  rw [Nat.add_zero,c,show Ascii.idx 0 = 0#64 from rfl,BitVec.add_zero] at a
  rw [p] at b
  rw [u] at d
  exact ⟨a,b,d⟩

theorem Files.cpuKey (f : Files i img m) (ok : Reloc.cpuKey img = true) (st : Bytes) :
    Cpu i.config (Node.Cpus.memory st (Node.blob pa dt :: m)) key := by
  simp only [Reloc.cpuKey,Bool.and_eq_true] at ok
  exact ⟨f.byte ok.1.1 st,f.byte ok.1.2 st,f.byte ok.2 st⟩

end M0.Runtime.Reloc
