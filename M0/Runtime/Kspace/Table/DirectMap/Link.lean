import M0.Runtime.Kspace.Table.DirectMap.Header
import M0.Runtime.Kspace.Table.DirectMap.Select
import M0.Runtime.Kspace.Table.DirectMap.Invoke
import M0.Runtime.Kspace.Table.DirectMap.Preserve
import M0.Runtime.Kspace.Table.Cursor.Approach.Finish
import M0.Runtime.WordCopy.Link

/-! Join the aligned copy, the first level selection and the map
call. The caller's cursor is recovered from the copied bytes, including
the two one-byte levels at the end of the structure. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 32768
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {v w x y limit : PAddr} {l : Depth}

open Iris.BI Iris.ProofMode

variable {r z q : State} {a : PAddr} {b : BootConfig}

structure Post (s t : State) (a limit : PAddr) (d : Nat) : Prop where
  object : Cursor.New.Return.Object t.mem a limit d (Stack.addr d + 48)
  trace : ∃ u, Invoke.Ready u d limit (first limit) ∧ Invoke.Post u t d limit (first limit)
  moved : ∃ m, WordCopy.Post s m (Stack.addr d + 80) (Stack.addr d + 240) 10 ∧
    ∃ w x y u, Initialized m u d 0 w x y ∧ Writes u.mem t.mem (physical (Stack.addr d + 208)) 16
  gp : t.regs.get 3 = s.regs.get 3
  saved : savedBounds t = savedBounds s

theorem Post.sizes (h : Post s t a limit d) :
    (t.regs.get 19).toNat + (first limit).width = limit.toNat ∧
    (t.regs.get 20).toNat = (direct 0).toNat + (first limit).width ∧
    (t.regs.get 25).toNat = (first limit).width := by
  obtain ⟨_,ready,post⟩ := h.trace
  exact post.exactSize ready

def allRows := WordCopy.rows ++ rows

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a limit : PAddr) (d : Nat) : Binary.Contract GF where
  entry := WordCopy.entry
  exitPC := exitPC
  code := allRows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t a limit d⌝ ∗ t.own cpu

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access
variable (p : Plan b) (ram : b.ram.Within machine.ram)
include p ram

theorem run (range : Cursor.Range limit) (h : Cursor.Approach.Finished r q s a limit d) :
    Binary.path phys K cpu cfg WordCopy.entry (s.own cpu) allRows exitPC
      iprop(∃ t : State, ⌜Post s t a limit d⌝ ∗ t.own cpu) := by
  obtain ⟨w,x,y,args,stage⟩ := h.prepared
  obtain ⟨m,transfer,copied⟩ := WordCopy.run cpu hc image access p ram (stage.memcpy args.room)
  have ret : jumpPc (s.regs.get 1) = entry := by rw [stage.link]; decide +kernel
  rw [ret] at transfer
  have ready := fromCopy range args.room h.limitReg h.endReg stage copied
  have beginPath := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (prepareRun ready)
  obtain ⟨live,init⟩ := prepared ready
  obtain ⟨u,probe,canMap,same,gp,saved⟩ := select cpu hc image access live args.room range
  obtain ⟨t,call,out⟩ := Invoke.run cpu hc image access canMap
  have obj := init.object (GF := GF) h.object args stage copied
  rw [← same] at obj
  refine transfer.append ((beginPath.append probe).append ?_)
  intro code valid
  have last := call code valid
  unfold Binary.resumeAt State.own at last ⊢
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨Hr,Hm⟩,HΦ⟩
  ihave %cursor := obj $$ Hm
  iapply last
  iframe Hw Hc Hclk Hp HT Hr Hm
  iintro Hc Hclk Hp HT Ht
  iapply HΦ $$ Hc Hclk Hp HT
  iexists t
  iframe Ht
  ipureintro
  refine ⟨objectAfter args.room cursor out.writes,⟨u,canMap,out⟩,
    ⟨m,copied,w,x,y,_,init,by rw [← same]; exact out.writes⟩,
    (out.keeps 3 (by decide)).trans (gp.trans (copied.keeps 3 (by decide))),?_⟩
  exact (show savedBounds t = savedBounds u from
    Prod.ext (out.keeps 9 (by decide)) (Prod.ext (out.keeps 18 (by decide)) (out.keeps 8 (by decide)))).trans
      (saved.trans (Prod.ext (copied.keeps 9 (by decide)) (Prod.ext (copied.keeps 18 (by decide)) (copied.keeps 8 (by decide)))))

theorem valid (range : Cursor.Range limit) (h : Cursor.Approach.Finished r q s a limit d) :
    (contract (GF := GF) cpu s a limit d).Valid phys K cpu cfg :=
  run cpu hc image access p ram range h

end M0.Runtime.Kspace.Table.DirectMap
