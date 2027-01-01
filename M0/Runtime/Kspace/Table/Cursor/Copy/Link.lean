import M0.Runtime.Kspace.Table.Cursor.Copy.Proof
import M0.Runtime.Kspace.Table.Cursor.New.Return.Client

/-! Both caller sequences accept the success tags of all four guards.
The caller may read arbitrary payloads from inactive slots. -/
namespace M0.Runtime.Kspace.Table.Cursor.Copy
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s t u : State} {d : Nat} {v w x y limit : PAddr}

theorem fromCallerAt {a source lo hi : PAddr} {r : RegMap} {g : New.Pack.Guard}
    (room : Room d) (stack : r.get 2 = Stack.addr d)
    (pack : New.Pack.PostAt s t a d source hi g) (out : New.Return.PostAt t u r d source lo hi g.level) :
    Ready u d (g.tag 0) (t.regs.get 11) (t.regs.get 12) (t.regs.get 13) := by
  have field (i : Nat) (hi : i < 4) :
      Read imageBank u.mem (Stack.addr d + BitVec.ofNat 64 (208 + 8 * i)) 8
        (t.regs.get (BitVec.ofNat 5 (10 + i))) := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
    exact out.slot i (by omega)
  have tag : Read imageBank u.mem (Stack.addr d + 208) 8 (t.regs.get 10) := field 0 (by decide)
  rw [show t.regs.get 10 = g.tag 0 from pack.result 0 (by decide)] at tag
  exact ⟨room,(out.regs 2 (by decide)).trans stack,out.space,tag,
    field 1 (by decide),field 2 (by decide),field 3 (by decide),by unfold New.Pack.Guard.tag; split <;> decide⟩

theorem fromCaller {a : PAddr} {r : RegMap}
    (room : Room d) (stack : r.get 2 = Stack.addr d)
    (pack : New.Pack.Post s t a limit d) (out : New.Return.Post t u r d limit) :
    Ready u d 0 (t.regs.get 11) (t.regs.get 12) (t.regs.get 13) := by
  have ready := fromCallerAt room stack pack out
  have empty : (New.Pack.directGuard limit).tag 0 = 0 := by
    change New.Pack.active limit 0 = 0
    unfold New.Pack.active New.Pack.selected
    cases wide limit <;> decide
  rw [empty] at ready
  exact ready

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem runAt (c : Call) (h : Ready s d v w x y) :
    ∃ t, Binary.path phys K cpu cfg c.entry (s.own cpu) c.rows exitPC (t.own cpu) ∧
      PostAt c s t d v w x y :=
  ⟨_,Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (execute c h),post c h⟩

theorem run (h : Ready s d v w x y) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t d v w x y :=
  runAt cpu hc bank access .linear h

theorem validAt (c : Call) (h : Ready s d v w x y) :
    (contractAt (GF := GF) cpu c s d v w x y).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access ⟨_,.exactRun (execute c h),post c h⟩

theorem valid (h : Ready s d v w x y) :
    (contract (GF := GF) cpu s d v w x y).Valid phys K cpu cfg :=
  validAt cpu hc bank access .linear h

end M0.Runtime.Kspace.Table.Cursor.Copy
