import M0.Runtime.Kspace.Table.Boot.KernelMap.Args.Proof
import M0.Runtime.Kspace.Table.Largest.Link

/-! The successful memcpy left its three saved words at the same
offsets as the descriptor mapping. Recover the kernel argument registers
and the actual iterator destination. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap.Args
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s t u v : State} {pa va n tag w x y : PAddr} {d : Nat}

open Iris.BI Iris.ProofMode

theorem afterCopy {q : State}
    (ready : Cursor.Copy.Ready q d tag w x y)
    (base : q.regs.get 9 = pa) (first : q.regs.get 18 = va) (size : q.regs.get 19 = n)
    (stage : Cursor.Copy.PostAt .kernel q s d tag w x y)
    (copied : WordCopy.Post s t (Stack.addr d + 80) (Stack.addr d + 240) 10) :
    Ready t d pa va n tag w x y := by
  obtain ⟨a,b,c⟩ := DirectMap.payload ready.room stage copied
  exact ⟨ready.room,copied.stack.trans stage.stack,copied.stackSpace stage.space,
    (copied.keeps 9 (by decide)).trans ((stage.keeps 9 (by decide)).trans base),
    (copied.keeps 18 (by decide)).trans ((stage.keeps 18 (by decide)).trans first),
    (copied.keeps 19 (by decide)).trans ((stage.keeps 19 (by decide)).trans size),
    (copied.keeps 20 (by decide)).trans stage.tag,a,b,c⟩

theorem Post.arguments (h : Post s t d pa va n tag w x y) (room : Cursor.Room d)
    (bound : 16 ≤ d) (valid : Largest.Valid pa va n) :
    Largest.Ready t d (d+184) pa va n := by
  have := room.aligned
  have := room.upper
  exact ⟨h.stack,h.space,h.dest.trans (Stack.plus _ _),h.low,h.high,h.bytes,
    ⟨room.aligned,bound,by omega,by omega,by omega⟩,valid⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s d pa va n tag w x y) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows Largest.entry (t.own cpu) ∧
      Post s t d pa va n tag w x y :=
  ⟨_,Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (execute h),post h⟩

theorem valid (h : Ready s d pa va n tag w x y) :
    (contract (GF := GF) cpu s d pa va n tag w x y).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.Boot.KernelMap.Args
