import M0.Runtime.Late.Rcu.Monitor.Resize.Body.Link
import M0.Runtime.Late.Rcu.Monitor.Resize.Installed

/-! Recover the callee frame without assuming extra stack bytes at boot.
Instruction ownership for the body remains a local requirement. -/
namespace M0.Runtime.Late.Rcu.Monitor.Resize.Body
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

open KernelStart

variable {b : BootConfig} {img : Image} {s z t : State} {r : FreeRAM}
    {x : BitVec 32} {a word parent : PAddr}

private theorem unchanged (t : State) (n : BitVec 32) :
    (outState t n).mem = t.mem := by
  unfold outState
  split <;> rfl

private theorem clearLayout (u : State) (sp : PAddr) :
    Shape u.mem (cleared u sp).mem := by
  have a : Shape u.mem (first u sp).mem :=
    Shape.put u.mem (phys (slot sp 72)) 8 (u.regs.get 0)
  have b : Shape (first u sp).mem (cleared u sp).mem :=
    Shape.put (first u sp).mem (phys (slot sp 96)) 8 ((first u sp).regs.get 0)
  exact a.trans b

theorem constructorLayout (s : State) (sp : PAddr) (n : BitVec 32) :
    Shape s.mem (finish s sp n).mem := by
  rw [finish,unchanged]
  obtain ⟨ra,fp,save⟩ := savedWrites (input s) sp
  have layout : Shape s.mem (sized (entered (input s) sp) n).mem :=
    ra.toShape.trans (fp.toShape.trans save.toShape)
  exact layout.trans (clearLayout (sized (entered (input s) sp) n) sp)

def caller := base stackTop
def vector := cell caller 120

theorem ready (p : Plan b) (h : Returned img b s z r a x word parent)
    (small : inlinePath b) (call : Boundary b z t) :
    Ready t caller vector := by
  rw [Boundary,ite_eq_left small] at call
  obtain ⟨lo,hi,post,count⟩ := call
  have layout : Shape (afterClaim z 0).mem (Monitor.finalState b z).mem := by
    rw [Monitor.finalState,ite_eq_left small.1]
    exact constructorLayout (afterClaim z 0) stackTop (cpuCount b)
  have space : Walk.StackSpace t.mem := fun hit =>
    post.layout.has (layout.has (claimSpace p h small.1 hit))
  refine ⟨post.stack,post.receiver,?_,?_,?_,post.cap,?_⟩
  · have pos := p.valid.hartsPos
    omega
  · intro item hit
    simp only [saves,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
        space (by decide +kernel)⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      space (by decide +kernel)⟩
  intro item hit
  simp only [saves,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {real : BootImage} {rsw : Nat → BitVec 2} {cfg : MConf}

theorem afterEntry (cpu : CPU) (hc : Config (GF := GF) cfg) (p : Plan b)
    (ram : b.ram.Within machine.ram) (h : Returned img b s z r a x word parent)
    (small : inlinePath b) (narrow : Kspace.Table.Cursor.wide b.limit = false)
    (call : Boundary b z t) :
    Binary.path phys (finalToken (GF := GF) b real r a word parent cpu rsw)
      cpu (finalConfig b a cfg) (Resize.checkpoint b) (t.own cpu) rows extendPC
      ((result t caller vector).own cpu) := by
  have installed := (Probe.installed (real := real) (rsw := rsw) cpu hc ram h small.1 narrow).1
  have allow := access (real := real) (rsw := rsw) cpu hc ram h small.1 narrow
  rw [Resize.checkpoint,ite_eq_left small,finalToken,ite_eq_left small.1]
  exact valid installed allow (ready p h small call)

end M0.Runtime.Late.Rcu.Monitor.Resize.Body
