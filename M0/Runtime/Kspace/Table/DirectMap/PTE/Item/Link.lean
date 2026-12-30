import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Proof
import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Client

/-! Both byte extractions are obtained from the live memory
ownership, first at entry and again after the temporary store.
Neither extraction requires an extra caller premise. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Item
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old pa : PAddr}
    {d k : Nat} {n : BitVec 16}

open Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem decodePath (h : Ready s d limit pa) :
    Binary.path phys K cpu cfg entry (s.own cpu) (code decode) stagePC
      ((decoded s d limit pa).own cpu) := by
  have parts := Setup.parts (GF := GF) h.layout.room h.space h.request
  intro code valid
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨Hr,Hm⟩,HΦ⟩
  ihave %flags := parts $$ Hm
  have exec := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (decodeRun h flags)
  have step := exec code valid
  unfold Binary.resumeAt State.own at step
  iapply step
  iframe Hw Hc Hclk Hp HT Hr Hm HΦ

theorem unpackPath (h : Ready s d limit pa) :
    Binary.path phys K cpu cfg stagePC ((decoded s d limit pa).own cpu) (code unpack) pagePC
      ((current s d limit pa).own cpu) := by
  have parts : owns (GF := GF) (decoded s d limit pa).mem ⊢
      ⌜BytesReady (scratch s.mem d limit) d limit⌝ := readable h.layout h.space h.request
  intro code valid
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨Hr,Hm⟩,HΦ⟩
  ihave %flags := parts $$ Hm
  have exec := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (unpackRun h flags)
  have step := exec code valid
  unfold Binary.resumeAt State.own at step
  iapply step
  iframe Hw Hc Hclk Hp HT Hr Hm HΦ

theorem resultPath (h : Ready s d limit pa) :
    Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC ((result s d limit pa).own cpu) := by
  have start := decodePath cpu hc image access h
  have mid := unpackPath cpu hc image access h
  have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (finishRun h)
  rw [rows,sites,code,List.map_append,List.map_append]
  exact (start.append mid).append last

theorem run (h : Ready s d limit pa) :
    Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC
      iprop(∃ t : State, ⌜Post s t d limit pa⌝ ∗ t.own cpu) := by
  apply (resultPath cpu hc image access h).consequence .rfl
  iintro H
  iexists result s d limit pa
  iframe H
  ipureintro
  exact post h

theorem valid (h : Ready s d limit pa) :
    (contract (GF := GF) cpu s d limit pa).Valid phys K cpu cfg :=
  run cpu hc image access h

end M0.Runtime.Kspace.Table.DirectMap.PTE.Item
