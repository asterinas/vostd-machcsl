import M0.Runtime.Early.EarlyCoverage
import M0.Memory.Init.InitMemParser
import M0.DeviceTree.Parser.RustFdtPacked

/-! Expose the checked search for the chosen node as an Iris path from
the first successful Once publication to the call of Chosen::bootargs.
The header-derived global, the actual device tree and the ELF data all
remain available to the continuation. -/

namespace M0.Early

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped
open Rust Rust.PostFdt

set_option maxHeartbeats 2800000
set_option maxRecDepth 16384

theorem chosenCounts : chosenSites.length = 24103 ∧ chosenRows.length = 904 := by
  decide +kernel

theorem chosenCoverage : ∀ x ∈ code chosenSites, x ∈ chosenRows := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  refine List.mem_map.mpr ⟨i, ?_, rfl⟩
  change i ∈ callSites ++ Sites.all.flatten
  rw [chosenSites, List.mem_append] at hi
  exact List.mem_append.mpr (hi.imp_right (replay_mem Sites.all route))

def globalWords (data : Fdt.Header) (i : Nat) : Addr :=
  Fdt.packAt dtbVA (BitVec.setWidth 64 (Fdt.word data 1)) (Fdt.word data) i

def headerOK (data : Fdt.Header) : Bool :=
  (List.range 7).all fun i => globalWords data i == slot i

theorem headerOK_eq (data : Fdt.Header) (h : headerOK data = true) :
    ∀ i < 7, globalWords data i = slot i :=
  fun i hi => beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem chosen_preserves : keeps 3 chosenSites = true := by
  rw [chosenSites, keeps, List.all_append, Bool.and_eq_true]
  exact ⟨by decide +kernel, keeps_replay (table := Sites.all) (by decide +kernel) route⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem chosenPath (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (stack ro dt : Bytes) (hr : ready r ∧ bootGP r) (hi : inputOK ro dt = true) :
    path (GF := GF) cpu c callerPC (State.own cpu ⟨r, startMem stack ro dt⟩)
      chosenRows chosenReturn (chosenResult cpu ro dt) := by
  have ht := chosenCertificate r stack ro dt
  obtain ⟨hr1, hd⟩ := sampled_eq ro dt hi
  rw [hr1, hd, startRegs_eq r hr.1] at ht
  exact path_subset (observe_boot cpu hc ht hr.2 chosen_preserves
    (checkChosen_sound cpu ro dt)) chosenCoverage

def callerState (cpu : CPU) (r : RegMap) (stack ro dt : Bytes) (w : Nat → Addr) : IProp GF :=
  iprop(gprFile cpu r ∗ words globalPA 7 w ∗ status oncePA 2 ∗
    block initStackPA initStackSize stack ∗ block initRoPA initRoSize ro ∗
    block (dtb + 40) (M0.bootConfig.dtbBytes - 40) dt)

theorem caller_start (cpu : CPU) (r : RegMap) (stack ro dt : Bytes) (w : Nat → Addr)
    (hw : ∀ i < 7, w i = slot i) :
    callerState (GF := GF) cpu r stack ro dt w ⊢
      State.own cpu ⟨r, startMem stack ro dt⟩ := by
  have hg : words (GF := GF) globalPA 7 w ⊢ block globalPA 56
      (fun i => nthByte (n := 8) (slot (i / 8)) (i % 8)) := by
    refine (words_block globalPA 7 w).trans (block_congr ?_)
    intro i hi
    rw [hw _ (by omega)]
  unfold globalPA at hg
  simp only [callerState, State.own, owns, startMem, Span.own, initStackPA, initStackSize,
    initRoPA, initRoSize, status, oncePA, globalPA]
  rw [show block (GF := GF) (KA.highPA KA.deviceTree + 0x38) 4 (nthByte (n := 4) 2) =
    bytesPointsTo (KA.highPA KA.deviceTree + 0x38) 4 (DFrac.own 1) 2 by rfl]
  iintro ⟨Hr, Hg, Ho, Hs, Hro, Hd⟩
  ihave Hw := hg $$ Hg
  iframe Hr Hs Hro Hd Hw
  iexact Ho

theorem chosenFromCaller (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (stack ro dt : Bytes) (data : Fdt.Header)
    (hr : ready r ∧ bootGP r) (hi : inputOK ro dt = true) (hg : headerOK data = true) :
    path (GF := GF) cpu c callerPC (callerState cpu r stack ro dt (globalWords data))
      chosenRows chosenReturn (chosenResult cpu ro dt) :=
  (chosenPath cpu hc r stack ro dt hr hi).consequence
    (caller_start cpu r stack ro dt _ (headerOK_eq data hg)) .rfl

end M0.Early
