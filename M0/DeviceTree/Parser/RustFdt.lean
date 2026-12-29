import M0.DeviceTree.Parser.RustFdtStore
import M0.DeviceTree.Parser.RustFdtPacked

/-! Successful return of the linked `Fdt::from_ptr`. All 40 input bytes
are preserved, the 16-byte private stack frame remains owned, and the
output is the slice and ten big-endian fields reconstructed in memory.
This proves the constructor's header tests, not validity of the DTB tree. -/

namespace M0.Rust.Fdt

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare M0.Mapped

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

def restoreRegs (r : RegMap) (s0 s1 : Addr) : RegMap := ((r.set 8 s0).set 9 s1).set 2 stackVA

def returnRegs (r : RegMap) (h : Header) : RegMap :=
  restoreRegs (magicReg (bodyRegs r h)) (r.get 8) (r.get 9)

theorem return_sp (r : RegMap) (h : Header) : (returnRegs r h).get 2 = stackVA := by rfl

theorem callee_saved (r : RegMap) (h : Header) :
    (returnRegs r h).get 1 = r.get 1 ∧ (returnRegs r h).get 8 = r.get 8 ∧
    (returnRegs r h).get 9 = r.get 9 := by exact ⟨rfl, rfl, rfl⟩

variable [platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem restorePath (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hsp : r.get 2 = spillVA) (hra : r.get 1 = fdtReturn)
    (s0 s1 : Addr) (F G : IProp GF) :
    path cpu c (rv_pc% KA.fromPtr [148]) iprop(gprFile cpu r ∗ F ∗ spills s0 s1 ∗ G)
      restoreRows fdtReturn iprop(gprFile cpu (restoreRegs r s0 s1) ∗ F ∗ spills s0 s1 ∗ G) := by
  let r1 := r.set 8 s0
  let r2 := r1.set 9 s1
  let r3 := r2.set 2 stackVA
  have a0 : r.get 2 + BitVec.signExtend 64 8#12 = (KA.sp - 0x88) := by
    rw [hsp]; decide +kernel
  have a1 : r1.get 2 + BitVec.signExtend 64 0#12 = spillVA := by
    rw [show r1.get 2 = spillVA from hsp]; decide +kernel
  have h0 := execSpecF_ldMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    (rv_pc% KA.fromPtr [148]) (rv_pc% KA.fromPtr [149]) 8#12 8 2 (by decide) r (KA.stackTop - 0x88) (DFrac.own 1) s0
    (by rw [a0]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [a0]; exact translate cpu hc _ _ _ (Or.inr (Or.inl rfl)))
  have h1 := execSpecF_ldMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    (rv_pc% KA.fromPtr [149]) (rv_pc% KA.fromPtr [150]) 0#12 9 2 (by decide) r1 (KA.stackTop - 0x90) (DFrac.own 1) s1
    (by rw [a1]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [a1]; exact translate cpu hc _ _ _ (Or.inr (Or.inl rfl)))
  have ret := execSpecF_ret cpu (DFrac.own 1) c false hc.hok.1 (rv_pc% KA.fromPtr [151]) (rv_pc% KA.fromPtr [152]) 1 r3
  rw [show r3.get 1 = fdtReturn from hra, show jumpPc fdtReturn = fdtReturn by decide +kernel] at ret
  unfold restoreRows
  refine step (pc' := (rv_pc% KA.fromPtr [149]))
    (P' := iprop(gprFile cpu r1 ∗ F ∗ spills s0 s1 ∗ G)) hc (h0.memAccess ?_) ?_
  · unfold spills
    iintro ⟨HF, ⟨H0, H1⟩, HG⟩
    iframe H0
    iintro H0
    iframe HF HG H0 H1
  refine step (pc' := (rv_pc% KA.fromPtr [150]))
    (P' := iprop(gprFile cpu r2 ∗ F ∗ spills s0 s1 ∗ G)) hc (h1.memAccess ?_) ?_
  · unfold spills
    iintro ⟨HF, ⟨H0, H1⟩, HG⟩
    iframe H1
    iintro H1
    iframe HF HG H0 H1
  refine step (pc' := (rv_pc% KA.fromPtr [151])) hc
    (regWrite (execSpecF_addi cpu _ c _ _ 16 2 2 (by decide) r2) stackVA
      (by rw [show r2.get 2 = spillVA from hsp]; decide +kernel)) ?_
  refine step (pc' := fdtReturn) hc ((ret.frame _).frameL _) ?_
  exact done cpu _ _ _

theorem constructorPath {blob : Addr} (place : Reachable blob) (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hsp : r.get 2 = stackVA) (hptr : r.get 11 = linearVA blob)
    (hout : r.get 10 = resultVA) (hra : r.get 1 = fdtReturn)
    (h : Header) (ha : Accepts h) (s0 s1 ptr len : Addr) (w : Words) :
    path (GF := GF) cpu c fdtEntry
      iprop(gprFile cpu r ∗ headerAt blob h ∗ spills s0 s1 ∗ result ptr len w)
      rows fdtReturn iprop(gprFile cpu (returnRegs r h) ∗ headerAt blob h ∗
        spills (r.get 8) (r.get 9) ∗ result (linearVA blob) (BitVec.setWidth 64 (word h 1)) (word h)) := by
  have p := parsePath place cpu c hc r hptr h ha iprop(spills s0 s1 ∗ result ptr len w)
  have b := bodyPath place cpu c hc r hsp hptr h s0 s1 (result ptr len w)
  have s := storePath cpu c hc (bodyRegs r h) h ha (output r h hout hptr) ptr len w
    (headerAt blob h) (spills (r.get 8) (r.get 9))
  have x := restorePath cpu c hc (magicReg (bodyRegs r h)) rfl hra (r.get 8) (r.get 9)
    (headerAt blob h) (result (linearVA blob) (BitVec.setWidth 64 (word h 1)) (word h))
  exact p.append ((b.append s).append x)

end M0.Rust.Fdt
