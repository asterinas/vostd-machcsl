import M0.DeviceTree.CPU.Cpu
import M0.Runtime.Allocation.Reject

/-! Checks for both early filtering and later descriptor rejection. Missing
properties and failed lookups are distinct. A malformed ID is never skipped. -/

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

def ignoredCpu (img : Image) (dt : File) (j : Nat) : Bool :=
  device? img dt j == some false ||
    (device? img dt j == some true && cpuKey img &&
      absentKey img dt regName 3 j (Fdt.word dt 36 / 4))

def rejectsCpu (img : Image) (dt : File) (j : Nat) : Bool :=
  status? img dt j == some false ||
    (status? img dt j == some true && (mmu? img dt j == some false ||
       (mmu? img dt j == some true && ignoredCpu img dt j)))

theorem Files.ignored (f : Files i img m) (ok : ignoredCpu img dt j = true) :
    Nonempty (Ignored i.config (Node.blob pa dt :: m) pa dt j) := by
  simp only [ignoredCpu,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with bad | ⟨⟨yes,key⟩,miss⟩
  · rcases f.inspect bad with ⟨absent,_⟩ | ⟨pos,_,n,req,nz,txt,lim,hit⟩
    · exact ⟨.noType absent⟩
    refine ⟨.wrong req nz txt ?_⟩
    unfold deviceAt at hit
    split at hit
    · subst n
      split at hit
      case isTrue => cases hit
      split at hit
      case isFalse => cases hit
      rename_i diff
      exact .compare (f.different lim diff)
    apply WrongType.width
    intro eq
    have mapped := f.mapped
    have h := congrArg BitVec.toNat eq
    rw [Ascii.idx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
    change n = 3 at h
    omega
  obtain ⟨typed⟩ := f.typed yes key
  exact ⟨.noReg typed (f.absent miss)⟩

theorem Files.failInfo (f : Files i img m) (ok : rejectsCpu img dt j = true) :
    Nonempty (FailInfo i.config (Node.blob pa dt :: m) pa dt j) := by
  simp only [rejectsCpu,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with bad | ⟨accepted,disabled⟩
  · rcases f.inspect bad with ⟨_,impossible⟩ | ⟨pos,_,n,req,nz,txt,lim,hit⟩
    · contradiction
    exact ⟨.status f.reader req nz txt (by rw [← Option.some.inj hit]; exact f.statusAt lim)⟩
  rcases disabled with no | ⟨enabled,skip⟩
  · exact ⟨.mmu f.reader (f.accepted accepted) (f.mode no)⟩
  obtain ⟨ignored⟩ := f.ignored skip
  exact ⟨.ignored f.reader (f.accepted accepted) (f.mode enabled) ignored⟩

theorem disjoint (img : Image) (dt : File) (j : Nat) :
    ¬ (acceptsCpu img dt j = true ∧ rejectsCpu img dt j = true) := by
  rintro ⟨yes,no⟩
  simp only [acceptsCpu,Bool.and_eq_true,beq_iff_eq] at yes
  obtain ⟨⟨⟨⟨status,mode⟩,dev⟩,reg⟩,key⟩ := yes
  simp [rejectsCpu,ignoredCpu,status,mode,dev,key,absentKey] at no
  simp [property,findKey,no] at reg

end M0.Runtime.Reloc
