import M0.DeviceTree.CPU.Values

/-! Recover the accepted processor-count path from the two files.
The stack record still comes from the child iterator. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

open M0.Runtime.Allocation.Processors

def acceptsCpu (img : Image) (dt : File) (j : Nat) : Bool :=
  (property img dt j Usable.statusKey 6 5).any (fun s => string dt s 3 && okay dt s) &&
  (property img dt j Usable.mmuKey 8 11).any (fun mm => string dt mm 9 && translated img dt mm) &&
  (property img dt j device 11 4).any (fun d => string dt d 2 && cpuBytes dt d) &&
  (property img dt j regName 3 4).isSome && cpuKey img

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat} {j : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {st : Bytes}

private theorem any {x : Option Nat} {check : Nat → Bool} (a : x.any check = true) :
    ∃ k, x = some k ∧ check k = true := by
  cases x with
  | none => cases a
  | some k => exact ⟨k,rfl,a⟩

theorem Files.info (f : Files i img m) (ok : acceptsCpu img dt j = true) :
    Nonempty (NodeInfo i.config (Node.blob pa dt :: m) pa dt j) := by
  simp only [acceptsCpu,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨s,mm⟩,d⟩,reg⟩,key⟩ := ok
  obtain ⟨s,status,a⟩ := any s
  obtain ⟨mm,mode,b⟩ := any mm
  obtain ⟨kind,device,c⟩ := any d
  obtain ⟨id,reg⟩ := Option.isSome_iff_exists.mp reg
  obtain ⟨hs,_,ns⟩ := f.request status
  obtain ⟨hm,_,nm⟩ := f.request mode
  obtain ⟨hd,_,nd⟩ := f.request device
  obtain ⟨hr,limit,_⟩ := f.request reg
  obtain ⟨txt,okay⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨mode,diff⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨kind,cpu⟩ := Bool.and_eq_true_iff.mp c
  refine ⟨⟨f.reader,_,_,_,_,hs,hm,hd,hr,⟨ns,nm,nd⟩,f.value txt (by decide),f.okay okay,
    f.value mode (by decide),f.diff diff,f.value kind (by decide),f.cpu cpu,f.cpuKey key,?_⟩⟩
  intro st k hk
  exact ⟨_,f.data st k (by omega)⟩

def cpuName (dt : File) (pos len : Nat) : Bool :=
  3 < len && len ≤ 15 && pos+len ≤ dt.size && cpuBytes dt pos && Dtb.byte dt (pos+3) == 64

structure HasChild (st : Bytes) (pa : PAddr) (dt : File) (j pos len : Nat) : Prop
    extends ChildData st pa dt j where
  ptr : read st 0x3e00 8 = location pa pos
  length : read st 0x3e08 8 = Ascii.idx len

theorem Files.child (f : Files i img m) {pos len : Nat} (name : cpuName dt pos len = true)
    (key : Reloc.cpuKey img = true) (h : HasChild st pa dt j pos len) :
    Child i.config (Node.blob pa dt :: m) st pa dt j (location pa pos) (Ascii.idx len) := by
  simp only [cpuName,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at name
  obtain ⟨⟨⟨⟨lo,hi⟩,fits⟩,cpu⟩,mark⟩ := name
  have size : (Ascii.idx len).toNat = len := by
    rw [Ascii.idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨h.toChildData,h.ptr,h.length,f.nonzero (by omega),by omega,by omega,f.cpu cpu,?_,f.cpuKey key⟩
  intro st
  have atMark := f.data (start := pos) st 3 (by omega)
  rw [mark] at atMark
  exact atMark

end M0.Runtime.Reloc
