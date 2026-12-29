import M0.Code.Advance
import M0.Runtime.Geometry.Pipeline.Scan
import M0.Runtime.Geometry.Pipeline.Allocator
import M0.Runtime.Geometry.Bridge

/-! From the aligned records at normalize_regions + 0x140 to the
CPU extension call. The middle trace is selected by the input data.
The framing guarantees and publication concern the full boot memory. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Pipeline
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Normalize M0.FrameMeta

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

open Iris Iris.BI Iris.ProofMode M0.Regions
open private M0.Runtime.Geometry.Selection.smaller from M0.Runtime.Geometry.Source

variable {rs : List Region} {top : Nat} {b : BootConfig} {s : State}

def start := rv_next% base [114]
def code := program.rows ++ Early.code Search.allSites

structure Trace (b : BootConfig) (rs : List Region) (top : Nat) (s t : State) : Prop where
  steps : ∃ u q, program.run b.ram start s 2058 = some (afterCopy,u) ∧
    Early.run afterCopy u (Search.sites rs top) b.ram = some (Copy.entry,q) ∧
    program.run b.ram Copy.entry q 3113 = some (KA.extensionInit,t)

structure Output (rs : List Region) (top : Nat) (m : Memory) (t : State) (vs : Bytes) : Prop where
  returned : Bridge.Returned (Search.result rs top) m t
  pub : Publication rs top t.mem vs

theorem Input.produce (h : Input rs top) (p : Allocation.Plan b allowHigh)
    (a : Aligned rs top s) (saved : Bridge.Saved s.mem) :
    ∃ t vs, Trace b rs top s t ∧ Output rs top s.mem t vs := by
  obtain ⟨u,fill,f⟩ := Buffers.runFor p saved.lo a.sep a.registers
  obtain ⟨q,scan,d⟩ := h.scan p.layout a saved.lo f
  have ra := d.keep (f.keep a.ra (by decide +kernel)) (by decide +kernel)
  have keep : ∀ {x n v}, Report.Word s.mem x n v → Geometry.Normalize.Outside x n →
      Report.Word q.mem x n v :=
    fun w free => d.keep (f.keep w free.2.1) free.2.2.1
  obtain ⟨x,copy,done⟩ := Geometry.Normalize.finish p saved.lo saved.hi a.sep
    (d.shape.trans f.shape) d.ready d.gp d.table ra keep
  obtain ⟨t,call,out⟩ := Bridge.handoff p h.capacity a.sep saved done
  have sep : View.separated t.mem := by unfold View.separated; rw [out.shape]; exact a.sep
  have space : View.available t.mem ⟨Report.info.toNat,Copy.infoSize⟩ := by
    unfold View.available; rw [out.shape]; exact saved.dest
  obtain ⟨vs,hv⟩ := View.take (base := Report.info) space
  exact ⟨t,vs,⟨u,q,fill,scan,Allocation.transfer copy call⟩,out,sep,
    M0.Runtime.Geometry.Selection.smaller hv,out.regions⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Trace.path [BootWindow] {t : State} (tr : Trace b rs top s t)
    (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    (within : b.ram.Within machine.ram) :
    Mapped.path (GF := GF) cpu cfg start (s.own cpu) code KA.extensionInit (t.own cpu) := by
  obtain ⟨u,q,first,middle,last⟩ := tr.steps
  have x := program.sound cpu hc within first
  have y := Early.run_pathIn within cpu cfg hc _ _ _ _ _ middle
  have z := program.sound cpu hc within last
  refine Replay.Program.embed ((x.append y).append z) ?_
  intro i hi
  rcases List.mem_append.mp hi with left|right
  · rcases List.mem_append.mp left with m|m
    · exact List.mem_append.mpr (Or.inl m)
    exact List.mem_append.mpr (Or.inr (List.map_subset (fun i : Site => (i.pc,i.row))
      (Search.sites_mem rs top) m))
  exact List.mem_append.mpr (Or.inl right)

def contract (cpu : CPU) (rs : List Region) (top : Nat) (s : State) : Binary.Contract GF where
  entry := start
  exitPC := KA.extensionInit
  code := code
  pre := s.own cpu
  post := iprop% ∃ (t : State) (vs : Bytes), ⌜Output rs top s.mem t vs⌝ ∗ t.own cpu

theorem Input.valid [BootWindow] (h : Input rs top) (cpu : CPU)
    {cfg : MConf} (hc : Config (GF := GF) cfg)
    (within : b.ram.Within machine.ram) (p : Allocation.Plan b allowHigh)
    (a : Aligned rs top s) (saved : Bridge.Saved s.mem) :
    (contract (GF := GF) cpu rs top s).Valid phys (T cpu) cpu cfg := by
  obtain ⟨t,vs,tr,out⟩ := h.produce p a saved
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence (tr.path cpu hc within)
  · iintro H; iexact H
  iintro H
  iexists t, vs
  iframe H
  ipureintro
  exact out

end M0.Runtime.Geometry.Pipeline
