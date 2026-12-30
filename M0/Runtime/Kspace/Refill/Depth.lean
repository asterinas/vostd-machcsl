import M0.Runtime.Kspace.Refill.Issued
import M0.Runtime.Kspace.Pool.Transfer.Link

/-! Follow the out-of-range recursion for as many levels as the owned
stack allows. The proof does not claim that the physical kernel stack
ends at this ownership boundary. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation FrameAllocator Metadata Metadata.Borrow Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

def depth := (Pool.stack - Stack.addr 0).toNat
def capacity := (depth - 192) / 64
def order (b : BootConfig) := ((inputs b).order true).toNat
def levels (b : BootConfig) := min (order b - 31) capacity
abbrev recursive (b : BootConfig) := (inputs b).move = some true ∧ 32 ≤ order b

def Progress (b : BootConfig) (s t : State) : Prop :=
  if recursive b then Pool.Transfer.Descended s t Buddy.set (KA.localPool+8) Pool.stack
    (order b) (levels b)
  else t = s

structure Result (img : Image) (b : BootConfig) (s t : State) : Prop where
  linked : ImageOK img
  trace : ∃ u v w, Issued img b s u v ∧ Pool.Balance.Post v w (inputs b) ∧ Progress b w t

variable {b : BootConfig} {s u v w : State} {img : Image}

theorem room (b : BootConfig) : 64*levels b + 192 ≤ depth := by
  have lower : 192 ≤ depth := by decide +kernel
  have bound : levels b ≤ (depth - 192) / 64 := Nat.min_le_right _ _
  omega

theorem Issued.args (issued : Issued img b s u v) (balanced : Pool.Balance.Post v w (inputs b))
    (moved : (inputs b).move = some true) :
    Pool.Transfer.Args w Buddy.set (KA.localPool+8) Pool.stack (order b) := by
  obtain ⟨_,_,_,_,_,_,_,served⟩ := issued.trace
  obtain ⟨src,dst,size⟩ := balanced.args _ moved
  refine ⟨(balanced.keeps 2 (by decide)).trans served.sp,src,dst,?_⟩
  rw [Pool.Transfer.ord,order,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact size

theorem descend [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (issued : Issued img b s u v)
    (balanced : Pool.Balance.Post v w (inputs b)) :
    ∃ t, Binary.path phys K cpu cfg (balanceTarget b) (w.own cpu)
      Pool.Transfer.descentRows (balanceTarget b) (t.own cpu) ∧ Progress b w t := by
  by_cases active : recursive b
  · have high : levels b + 31 ≤ order b := by
      have le : levels b ≤ order b - 31 := Nat.min_le_left _ _
      have lower := active.2
      omega
    have space : Walk.StackSpace w.mem := by rw [balanced.mem]; exact issued.framed.space
    have layouts := Pool.Transfer.layouts (sp := Pool.stack) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (room b)
    obtain ⟨t,path,done⟩ := Pool.Transfer.run cpu hc bank access (issued.args balanced active.1)
      space layouts high ((inputs b).order true).isLt
    rw [balanceTarget,ite_eq_left active.1]
    exact ⟨t,path,by rw [Progress,ite_eq_left active]; exact done⟩
  exact ⟨w,Replay.Program.embedTransition (Binary.done cpu _ _ _) (List.nil_subset _),
    by rw [Progress,ite_eq_right active]⟩

end M0.Runtime.Kspace.Refill
