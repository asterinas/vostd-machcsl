import M0.DeviceTree.Parser.Search
import M0.Runtime.Allocation.CountNode

/-! Extract byte and small-string facts from checked slices of an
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
  start + (n+2) ≤ dt.size &&
    (List.range (n+2)).all (fun j => (Dtb.byte dt (start+j)).toNat < 128) &&
    Dtb.byte dt (start+n) != 0 && Dtb.byte dt (start+(n+1)) == 0

theorem Files.value (f : Files i img m) (ok : string dt start n = true) (short : n+2 < 16) :
    AsStr.Value i.config.ram (Node.blob pa dt :: m) (location pa start) n := by
  simp only [string,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    bne_iff_ne,beq_iff_eq] at ok
  obtain ⟨⟨⟨fits,ascii⟩,nz⟩,zero⟩ := ok
  have text := Ascii.textFile i (Nat.le_of_lt f.above) f.mapped m start (n+2) fits ascii
    (by intro h; omega)
  exact ⟨text,⟨_,f.atByte (start := start) n (by omega) rfl,ascii n (by omega),nz⟩,
    f.atByte _ (by omega) zero⟩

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
