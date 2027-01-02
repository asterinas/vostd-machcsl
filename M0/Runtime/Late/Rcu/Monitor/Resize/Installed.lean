import M0.Runtime.Late.Rcu.Monitor.Installed
import M0.Runtime.Late.Rcu.Monitor.Resize.Caller

/-! Recover the inline transfer frame from the installed kernel stack.
Only the inline branch consumes the reserved resize call sites. -/
namespace M0.Runtime.Late.Rcu.Monitor.Resize
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open KernelStart

variable {b : BootConfig} {img : Image} {s z : State} {r : FreeRAM}
    {x : BitVec 32} {a word parent : PAddr}

theorem frameOfSpace {m : Memory} (space : Walk.StackSpace m) : Frame m (base stackTop) := by
  intro off hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      space (by decide +kernel)⟩

theorem reserved : rows ⊆ Format.Console.program.rows := by
  have eq : rows = resizeReserve := by rfl
  rw [eq]
  exact List.Subset.trans (List.subset_append_right ..) descriptorSites

/-- Keep the previous endpoint unless the constructor can build the
mask inline. The branch condition uses the boot count proved at LWU. -/
def inlinePath (b : BootConfig) : Prop := prepared b = true ∧ b.harts ≤ 128

instance (b : BootConfig) : Decidable (inlinePath b) := by
  unfold inlinePath
  infer_instance

def checkpoint (b : BootConfig) : PAddr :=
  if inlinePath b then KA.monitorResize else Monitor.checkpoint b

def Boundary (b : BootConfig) (z t : State) : Prop :=
  if inlinePath b then
    ∃ lo hi, Post (Monitor.finalState b z) t (base stackTop) lo hi ∧
      (t.regs.get 11).toNat = (b.harts + 63) / 64
  else t = Monitor.finalState b z

theorem destinationOf (p : Plan b) (yes : prepared b = true) :
    checkpoint b = if b.harts ≤ 128 then KA.monitorResize else KA.monitorGrow := by
  simp only [checkpoint,inlinePath,yes,true_and,Monitor.destinationOf p yes]
  split <;> rfl

/-- The actual size argument covers every hart and uses the fewest
64-bit words possible. Both callees receive the same size, but the
inline call uses the copied vector and supplies an extra fill argument. -/
structure Arguments (b : BootConfig) (t : State) : Prop where
  count : (t.regs.get 11).toNat = (b.harts + 63) / 64
  covers : b.harts ≤ (t.regs.get 11).toNat * 64
  minimal : ∀ k : Nat, b.harts ≤ k * 64 → (t.regs.get 11).toNat ≤ k
  callee : if (t.regs.get 11).toNat ≤ 2 then
      checkpoint b = KA.monitorResize ∧ t.regs.get 10 = cell (base stackTop) 120 ∧ t.regs.get 12 = 0
    else checkpoint b = KA.monitorGrow ∧ t.regs.get 10 = base stackTop + 72

theorem Boundary.arguments {t : State} (h : Boundary b z t) (p : Plan b)
    (yes : prepared b = true) : Arguments b t := by
  have count : (t.regs.get 11).toNat = (b.harts + 63) / 64 := by
    unfold Boundary at h
    split at h
    · obtain ⟨_,_,_,size⟩ := h
      exact size
    rename_i large
    have big : 128 < (cpuCount b).toNat := by
      rw [cpuCount_nat p]
      exact Nat.lt_of_not_ge (fun fit => large ⟨yes,fit⟩)
    rw [h,Monitor.finalState,ite_eq_left yes,((capacityAtExit (afterClaim z 0) stackTop (cpuCount b)).2 big).1,wordCount,cpuCount_nat p]
  refine ⟨count,by omega,fun k room => by omega,?_⟩
  rw [destinationOf p yes]
  split
  · have fit : b.harts ≤ 128 := by omega
    rw [Boundary,ite_eq_left (show inlinePath b from ⟨yes,fit⟩)] at h
    obtain ⟨_,_,post,_⟩ := h
    exact ⟨ite_eq_left fit,post.receiver,post.fill⟩
  have big : 128 < b.harts := by omega
  rw [Boundary,ite_eq_right (show ¬inlinePath b from fun ok => Nat.not_le.mpr big ok.2)] at h
  rw [h,Monitor.finalState,ite_eq_left yes]
  exact ⟨ite_eq_right (Nat.not_le.mpr big),((capacityAtExit (afterClaim z 0) stackTop (cpuCount b)).2
    (by rw [cpuCount_nat p]; exact big)).2⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {real : BootImage} {rsw : Nat → BitVec 2} {cfg : MConf}

theorem afterInline (cpu : CPU) (hc : Config (GF := GF) cfg) (p : Plan b)
    (ram : b.ram.Within machine.ram) (h : Returned img b s z r a x word parent)
    (yes : prepared b = true) (small : Kspace.Table.Cursor.wide b.limit = false)
    (fits : b.harts ≤ 128) :
    ∃ t lo hi, Post (Monitor.finalState b z) t (base stackTop) lo hi ∧
      (t.regs.get 11).toNat = (b.harts + 63) / 64 ∧
      Binary.path phys (finalToken (GF := GF) b real r a word parent cpu rsw)
        cpu (finalConfig b a cfg) (Monitor.checkpoint b) ((Monitor.finalState b z).own cpu)
        rows KA.monitorResize (t.own cpu) := by
  have installed := (Probe.installed (real := real) (rsw := rsw) cpu hc ram h yes small).1
  have allow := access (real := real) (rsw := rsw) cpu hc ram h yes small
  have slots := frameOfSpace (claimSpace p h yes)
  have nextCall := enterResize (s := afterClaim z 0) (sp := stackTop) (n := cpuCount b)
    installed allow slots (by rw [cpuCount_nat p]; exact fits)
  rw [cpuCount_nat p] at nextCall
  simp only [Monitor.checkpoint,Monitor.finalState,finalToken,ite_eq_left yes]
  exact nextCall

theorem advance (cpu : CPU) (hc : Config (GF := GF) cfg) (p : Plan b)
    (ram : b.ram.Within machine.ram) (h : Returned img b s z r a x word parent)
    (small : Kspace.Table.Cursor.wide b.limit = false) :
    ∃ t, Boundary b z t ∧
      Binary.path phys (finalToken (GF := GF) b real r a word parent cpu rsw)
        cpu (finalConfig b a cfg) (Monitor.checkpoint b) ((Monitor.finalState b z).own cpu)
        rows (checkpoint b) (t.own cpu) := by
  unfold Boundary checkpoint
  by_cases fits : inlinePath b
  · obtain ⟨t,lo,hi,post,count,path⟩ := afterInline (real := real) (rsw := rsw)
      cpu hc p ram h fits.1 small fits.2
    simp only [ite_eq_left fits]
    exact ⟨t,⟨lo,hi,post,count⟩,path⟩
  simp only [ite_eq_right fits]
  refine ⟨_,rfl,?_⟩
  intro elf _
  unfold Binary.resumeAt
  iintro ⟨_,Hc,Hclk,Hp,HT,Hz,HΦ⟩
  iapply HΦ $$ Hc Hclk Hp HT Hz

end M0.Runtime.Late.Rcu.Monitor.Resize
