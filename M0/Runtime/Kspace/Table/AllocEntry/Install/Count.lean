import M0.Runtime.Kspace.Table.AllocEntry.Install.Spec
import M0.Runtime.Metadata.Steps
import M0.Code.Project

/-! The parent counter is signed on load and unsigned on store. Low
sixteen bits therefore implement addition modulo 2^16, with no wrap
at the loop's child-count bound. These instructions use the descriptor
mapping, separately from the direct-map store of the PTE. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Install
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {s : State} {n : BitVec 16} {pa va : PAddr}

theorem lowHalf (n : BitVec 16) : Store.sh.value (n.signExtend 64 + 1) = n+1 := by
  have low : (n.signExtend 64).extractLsb' 0 16 = n := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb',Nat.zero_add,BitVec.getLsbD_signExtend,ite_eq_left hi,
      decide_eq_true hi,decide_eq_true (by omega : i < 64),Bool.true_and,Bool.true_and]
  change (n.signExtend 64 + 1).extractLsb' 0 16 = n+1
  rw [BitVec.extractLsb'_add (by decide),low]
  rfl

def read (s : State) (n : BitVec 16) := s.set 11 (n.signExtend 64)
def lifted (s : State) (n : BitVec 16) := (read s n).set 11 (n.signExtend 64 + 1)
def written (s : State) (pa : PAddr) (n : BitVec 16) : State :=
  ⟨(lifted s n).regs,put pa 2 (n+1) s.mem⟩

theorem incRun (s : State) (n : BitVec 16) :
    Early.run incPC (read s n) inc imageBank = some (publishPC,lifted s n) := by
  apply Instruction.link (ops := rv_ops% inc) (by kernel_rfl)
  erw [Steps.addi (n.signExtend 64 + 1)]
  rfl

theorem doneRun (s : State) : Early.run donePC s done imageBank = some (leavePC,s) := by
  kernel_rfl

def countRows := [(countPC,count)] ++ code inc ++ [(publishPC,publish)] ++ code done

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Access cpu cfg K)

include hc access

private theorem loadHalf (dyn : Fill.Writable cpu cfg K va pa 2)
    (trans : transSpecA cpu cfg K va (.Load .Data) pa)
    (ptr : s.regs.get 10 = va) (word : Word s.mem pa 2 n) :
    Binary.path phys K cpu cfg countPC (s.own cpu) [(countPC,count)] incPC
      ((read s n).own cpu) := by
  have addr : s.regs.get 10 + (0 : BitVec 12).signExtend 64 = va := by
    rw [ptr]; exact BitVec.add_zero _
  have op := execSpecF_lhMapped cpu cfg false KA.rootPPN hc.hok K access.token
    countPC incPC 0 11 10 (by decide) s.regs pa (.own 1) n
    (by rw [addr]; exact dyn.aligned) dyn.ram dyn.physical (by rw [addr]; exact trans)
  have decoded : count.op.ast = .LOAD (0,.Regidx 10,.Regidx 11,false,2) := by rfl
  rw [← decoded] at op
  have own := Early.access_own (GF := GF) word
  exact access.step (i := count) hc (op.memAccess own) (Binary.done cpu _ _ _)
    ((by decide +kernel : CodeRange countPC 4).start (by decide))

theorem counter (image : imageBank.Within machine.ram)
    (dyn : Metadata.Claim.Dynamic cpu cfg K va pa)
    (ptr : s.regs.get 10 = va) (word : Word s.mem pa 2 n) :
    Binary.path phys K cpu cfg countPC (s.own cpu) countRows leavePC
      ((written s pa n).own cpu) := by
  have writable : Fill.Writable cpu cfg K va pa 2 := by
    refine ⟨by have := dyn.aligned; omega,?_,by have := dyn.physical; omega,dyn.store⟩
    obtain ⟨lo,hi⟩ := dyn.ram
    exact ⟨lo,by omega⟩
  have get := loadHalf cpu hc access writable dyn.load ptr word
  have add := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (incRun s n)
  have set := Fill.storeAt cpu hc access (s := lifted s n) .sh writable publishPC publish
    10 11 0 (n+1) (by change s.regs.get 10 + 0#64 = _; rw [BitVec.add_zero,ptr])
    (lowHalf n) ⟨_,word⟩
  have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (doneRun (written s pa n))
  exact ((get.append add).append set).append last

end M0.Runtime.Kspace.Table.AllocEntry.Install
