import M0.DeviceTree.CPU.Values
import M0.DeviceTree.CPU.Classify.Proof

/-! Recover the accepted processor-count path from the two files.
The stack record still comes from the child iterator. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

open M0.Runtime.Allocation.Processors

def deviceAt (img : Image) (dt : File) (pos n : Nat) : Option Bool :=
  if n = 3 then
    if cpuBytes dt pos then some true
    else if differentKey img dt pos key 3 then some false else none
  else some false

def device? (img : Image) (dt : File) (j : Nat) :=
  inspectText img dt j device 11 false (deviceAt img dt)

def acceptsCpu (img : Image) (dt : File) (j : Nat) : Bool :=
  status? img dt j == some true && mmu? img dt j == some true &&
  device? img dt j == some true &&
  ((property img dt j regName 3 4).isSome || (property img dt j regName 3 8).isSome) && cpuKey img

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat} {j : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {st : Bytes}

theorem Files.accepted (f : Files i img m) (ok : status? img dt j = some true) :
    StatusInfo i.config (Node.blob pa dt :: m) pa dt j := by
  rcases f.inspect ok with ⟨absent,_⟩ | ⟨pos,_,n,req,nz,txt,lim,hit⟩
  · exact .missing absent
  exact .present req nz txt (by rw [← Option.some.inj hit]; exact f.statusAt lim)

theorem Files.mode (f : Files i img m) {yes : Bool} (ok : mmu? img dt j = some yes) :
    MmuInfo i.config (Node.blob pa dt :: m) pa dt j yes := by
  rcases f.inspect ok with ⟨absent,rfl⟩ | ⟨pos,_,n,req,nz,txt,lim,hit⟩
  · exact .missing absent
  exact .present req nz txt (f.mmuAt lim hit)

theorem Files.typed (f : Files i img m) (d : device? img dt j = some true)
    (key : Reloc.cpuKey img = true) :
    Nonempty (DeviceType i.config (Node.blob pa dt :: m) pa dt j) := by
  rcases f.inspect d with ⟨_,bad⟩ | ⟨kind,size,visible,hd,nd,text,_,c⟩
  · contradiction
  unfold deviceAt at c
  split at c
  case isFalse => cases c
  subst visible
  split at c
  case isFalse => split at c <;> cases c
  rename_i cpu
  exact ⟨⟨_,size,hd,nd,text,f.cpu cpu,f.cpuKey key⟩⟩

theorem Files.info (f : Files i img m) (ok : acceptsCpu img dt j = true) :
    Nonempty (NodeInfo i.config (Node.blob pa dt :: m) pa dt j) := by
  simp only [acceptsCpu,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨s,mm⟩,d⟩,reg⟩,key⟩ := ok
  obtain ⟨typed⟩ := f.typed d key
  obtain ⟨n,id,reg,width⟩ : ∃ n id, property img dt j regName 3 n = some id ∧
      (n = 4 ∨ n = 8) := by
    simp only [Bool.or_eq_true,Option.isSome_iff_exists] at reg
    rcases reg with ⟨id,hit⟩ | ⟨id,hit⟩
    · exact ⟨4,id,hit,Or.inl rfl⟩
    exact ⟨8,id,hit,Or.inr rfl⟩
  obtain ⟨hr,limit,_⟩ := f.request reg
  refine ⟨⟨f.reader,f.accepted s,f.mode mm,typed,_,n,width,hr,?_⟩⟩
  intro st k hk
  exact ⟨_,f.data st k (by omega)⟩

def cpuName (dt : File) (pos len : Nat) : Bool :=
  3 < len && len ≤ 15 && pos+len ≤ dt.size && cpuBytes dt pos && Dtb.byte dt (pos+3) == 64

structure HasChild (st : Bytes) (pa : PAddr) (dt : File) (j pos len : Nat) : Prop
    extends ChildData st pa dt j where
  ptr : read st 0x3e00 8 = location pa pos
  length : read st 0x3e08 8 = Ascii.idx len

theorem Files.child (f : Files i img m) {pos len : Nat}
    (name : (cpuName dt pos len || Classify.check img dt pos len true) = true)
    (key : Reloc.cpuKey img = true) (h : HasChild st pa dt j pos len) :
    Child i.config (Node.blob pa dt :: m) st pa dt j (location pa pos) (Ascii.idx len) := by
  rw [Bool.or_eq_true] at name
  rcases name with name | checked
  case inr =>
    have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
    refine ⟨h.toChildData,h.ptr,h.length,f.nonzero (by omega),?_⟩
    intro t size _ _ _ _ live ptr
    exact Classify.execute f checked live ptr size
  simp only [cpuName,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at name
  obtain ⟨⟨⟨⟨lo,hi⟩,fits⟩,cpu⟩,mark⟩ := name
  have size : (Ascii.idx len).toNat = len := by
    rw [Ascii.idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨h.toChildData,h.ptr,h.length,f.nonzero (by omega),?_⟩
  intro t field
  apply Pack.short
  refine ⟨?_,by omega,by omega,f.cpu cpu t,?_,f.cpuKey key t⟩
  · rw [← field]
    exact stackRead t _ Name.lengthPA 0x3e08 (by decide +kernel) (by decide +kernel)
  have atMark := f.data (start := pos) t 3 (by omega)
  rw [mark] at atMark
  exact atMark

end M0.Runtime.Reloc
