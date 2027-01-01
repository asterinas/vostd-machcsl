import M0.Runtime.Kspace.Table.Largest.Caller.Proof
import M0.Runtime.Kspace.Table.Largest.Link

/-! Pass the caller's checked bounds to largest_pages. The destination
starts one word above the incoming SP, below the cursor header. -/
namespace M0.Runtime.Kspace.Table.Largest.Caller
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s t u v : State} {pa va n tag w x y : PAddr} {d o : Nat}

open Iris.BI Iris.ProofMode

theorem Post.arguments (h : Post s t d pa va n tag w x y) (room : Cursor.Room d)
    (enough : n.toNat ≤ (s.regs.get 18).toNat) (bound : 16 ≤ d) (valid : Valid pa va n) :
    Largest.Ready t d (d+8) pa va n := by
  have useAll : amount (s.regs.get 18) n = n := by
    have ge : (s.regs.get 18).ult n = false :=
      Bool.eq_false_iff.mpr fun lt => Nat.not_lt.mpr enough (BitVec.ult_iff_toNat_lt.mp lt)
    rw [amount,fits,ge]
    rfl
  have := room.aligned
  have := room.upper
  exact ⟨h.stack,h.space,h.dest.trans (Stack.plus _ _),h.low,h.high,h.bytes.trans useAll,
    ⟨room.aligned,bound,by omega,by omega,by omega⟩,valid⟩

theorem afterCopy {q : State}
    (ready : Cursor.Copy.Ready q d tag w x y)
    (base : q.regs.get 9 = pa) (first : q.regs.get 19 = va) (size : q.regs.get 20 = n)
    (stage : Cursor.Copy.PostAt .descriptors q s d tag w x y)
    (copied : WordCopy.Post s t (Stack.addr d + 80) (Stack.addr d + 240) 10) :
    Ready t d pa va n tag w x y := by
  obtain ⟨a,b,c⟩ := DirectMap.payload ready.room stage copied
  exact ⟨ready.room,copied.stack.trans stage.stack,copied.stackSpace stage.space,
    (copied.keeps 9 (by decide)).trans ((stage.keeps 9 (by decide)).trans base),
    (copied.keeps 19 (by decide)).trans ((stage.keeps 19 (by decide)).trans first),
    (copied.keeps 20 (by decide)).trans ((stage.keeps 20 (by decide)).trans size),
    (copied.keeps 21 (by decide)).trans stage.tag,a,b,c⟩

def initialRows := rows ++ Largest.rows

structure Entered (s u : State) (d : Nat) (pa va n tag w x y : PAddr) : Prop where
  trace : ∃ t, Post s t d pa va n tag w x y ∧ Largest.Post t u d (d+8) pa va n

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

theorem makeIterator (h : Ready s d pa va n tag w x y)
    (enough : n.toNat ≤ (s.regs.get 18).toNat) (bound : 16 ≤ d) (ok : Valid pa va n) :
    ∃ u, Binary.path phys K cpu cfg entry (s.own cpu) initialRows returnPC (u.own cpu) ∧
      Entered s u d pa va n tag w x y := by
  obtain ⟨t,first,out⟩ := run cpu hc image access h
  obtain ⟨u,last,done⟩ := Largest.run cpu hc image access (out.arguments h.room enough bound ok)
  have addr : jumpPc (t.regs.get 1) = returnPC := by rw [out.ra]; decide +kernel
  rw [addr] at last
  exact ⟨u,first.append last,t,out,done⟩

end M0.Runtime.Kspace.Table.Largest.Caller
