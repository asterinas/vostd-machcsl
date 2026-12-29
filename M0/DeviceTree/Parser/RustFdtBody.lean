import M0.DeviceTree.Parser.RustFdtParse

/-! The remaining header loads and computations. Every field written to
the result is the corresponding big-endian word of the original header. -/

namespace M0.Rust.Fdt

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare M0.Mapped

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def spillVA : Addr := (KA.sp - 0x90)
def saveRegs (r : RegMap) : RegMap := r.set 2 spillVA
def bodyRegs (r : RegMap) (h : Header) : RegMap := run h (saveRegs (parseRegs r h)) bodyMoves

structure Output (blob : Addr) (r : RegMap) (h : Header) : Prop where
  out : r.get 10 = resultVA
  ptr : r.get 11 = linearVA blob
  len : r.get 31 = BitVec.setWidth 64 (word h 1)
  total : r.get 12 = sizeValue h
  field2 : r.get 13 = BitVec.setWidth 64 (word h 2)
  field3 : r.get 14 = BitVec.setWidth 64 (word h 3)
  field4 : r.get 15 = BitVec.setWidth 64 (word h 4)
  field5 : r.get 16 = BitVec.setWidth 64 (word h 5)
  field6 : r.get 7 = BitVec.setWidth 64 (word h 6)
  field7 : r.get 17 = BitVec.setWidth 64 (word h 7)
  field8 : r.get 6 = BitVec.setWidth 64 (word h 8)
  field9 : r.get 5 = BitVec.setWidth 64 (word h 9)

theorem output {blob : Addr} (r : RegMap) (h : Header) (hout : r.get 10 = resultVA) (hptr : r.get 11 = linearVA blob) :
    Output blob (bodyRegs r h) h := by
  refine ⟨hout, hptr, slice_size h, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (BitVec.or_comm (lowBytes (h 10) (h 11)) (highBytes (h 8) (h 9))).trans (packed h 2)
  · exact packed h 3
  · exact packed h 4
  · exact packed h 5
  · exact packed h 6
  · exact packed h 7
  · exact packed h 8
  · exact packed h 9

variable [platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem savePath (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hsp : r.get 2 = stackVA) (s0 s1 : Addr) (F G : IProp GF) :
    path cpu c (rv_pc% KA.fromPtr [41]) iprop(gprFile cpu r ∗ F ∗ spills s0 s1 ∗ G)
      saveRows (rv_pc% KA.fromPtr [44]) iprop(gprFile cpu (saveRegs r) ∗ F ∗ spills (r.get 8) (r.get 9) ∗ G) := by
  let r1 := saveRegs r
  have a0 : r1.get 2 + BitVec.signExtend 64 8#12 = (KA.sp - 0x88) := by
    simp +decide [r1, saveRegs, spillVA, RegMap.get]
  have a1 : r1.get 2 + BitVec.signExtend 64 0#12 = spillVA := by
    simp +decide [r1, saveRegs, RegMap.get]
  have h0 := execSpecF_sdMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    (rv_pc% KA.fromPtr [42]) (rv_pc% KA.fromPtr [43]) 8#12 2 8 r1 (KA.stackTop - 0x88) s0
    (by rw [a0]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [a0]; exact translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inl rfl))))
  have h1 := execSpecF_sdMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    (rv_pc% KA.fromPtr [43]) (rv_pc% KA.fromPtr [44]) 0#12 2 9 r1 (KA.stackTop - 0x90) s1
    (by rw [a1]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [a1]; exact translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inl rfl))))
  rw [show r1.get 8 = r.get 8 by rfl] at h0
  rw [show r1.get 9 = r.get 9 by rfl] at h1
  unfold saveRows
  refine step (pc' := (rv_pc% KA.fromPtr [42])) hc
    (regWrite (execSpecF_addi cpu _ c _ _ 0xff0 2 2 (by decide) r)
      spillVA (by rw [hsp]; decide +kernel)) ?_
  refine step (pc' := (rv_pc% KA.fromPtr [43]))
    (P' := iprop(gprFile cpu r1 ∗ F ∗ spills (r.get 8) s1 ∗ G)) hc (h0.memAccess ?_) ?_
  · unfold spills
    iintro ⟨HF, ⟨H0, H1⟩, HG⟩
    iframe H0
    iintro H0
    iframe HF HG H0 H1
  refine step (pc' := (rv_pc% KA.fromPtr [44]))
    (P' := iprop(gprFile cpu r1 ∗ F ∗ spills (r.get 8) (r.get 9) ∗ G)) hc (h1.memAccess ?_) ?_
  · unfold spills
    iintro ⟨HF, ⟨H0, H1⟩, HG⟩
    iframe H1
    iintro H1
    iframe HF HG H0 H1
  exact done cpu _ _ _

theorem bodyPath {blob : Addr} (place : Reachable blob) (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hsp : r.get 2 = stackVA) (hptr : r.get 11 = linearVA blob)
    (h : Header) (s0 s1 : Addr) (F : IProp GF) :
    path cpu c (rv_pc% KA.fromPtr [41]) iprop(gprFile cpu (parseRegs r h) ∗ headerAt blob h ∗ spills s0 s1 ∗ F)
      (saveRows ++ code (rv_pc% KA.fromPtr [44]) bodyMoves) (rv_pc% KA.fromPtr [134])
      iprop(gprFile cpu (bodyRegs r h) ∗ headerAt blob h ∗ spills (r.get 8) (r.get 9) ∗ F) := by
  have hs := savePath cpu c hc (parseRegs r h) hsp s0 s1 (headerAt blob h) F
  have hm := read_path cpu c hc (linear cpu c hc place) (rv_pc% KA.fromPtr [44]) (rv_pc% KA.fromPtr [134])
    (saveRegs (parseRegs r h)) hptr h iprop(spills (r.get 8) (r.get 9) ∗ F) bodyMoves
  exact hs.append hm

end M0.Rust.Fdt
