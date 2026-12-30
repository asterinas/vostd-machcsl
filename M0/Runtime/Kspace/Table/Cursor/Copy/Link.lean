import M0.Runtime.Kspace.Table.Cursor.Copy.Proof
import M0.Runtime.Kspace.Table.Cursor.New.Return.Client

/-! The level-three and level-four return paths both have an
inactive first guard. The caller may read an arbitrary payload. -/
namespace M0.Runtime.Kspace.Table.Cursor.Copy
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s t u : State} {d : Nat} {v w x y limit : PAddr}

theorem fromCaller {a : PAddr} {r : RegMap}
    (room : Room d) (stack : r.get 2 = Stack.addr d)
    (pack : New.Pack.Post s t a limit d) (out : New.Return.Post t u r d limit) :
    Ready u d 0 (t.regs.get 11) (t.regs.get 12) (t.regs.get 13) := by
  have zero : t.regs.get 10 = 0 := by
    have empty : New.Pack.active limit 0 = 0 := by
      unfold New.Pack.active New.Pack.selected
      cases wide limit <;> decide
    exact (pack.result 0 (by decide)).trans empty
  have field (i : Nat) (hi : i < 4) :
      Read imageBank u.mem (Stack.addr d + BitVec.ofNat 64 (208 + 8 * i)) 8
        (t.regs.get (BitVec.ofNat 5 (10 + i))) := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
    exact out.slot i (by omega)
  have tag : Read imageBank u.mem (Stack.addr d + 208) 8 (t.regs.get 10) := field 0 (by decide)
  rw [zero] at tag
  exact ⟨room,(out.regs 2 (by decide)).trans stack,out.space,tag,
    field 1 (by decide),field 2 (by decide),field 3 (by decide),by decide⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem run (h : Ready s d v w x y) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t d v w x y :=
  ⟨_,Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (execute h),post h⟩

theorem valid (h : Ready s d v w x y) :
    (contract (GF := GF) cpu s d v w x y).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access ⟨_,.exactRun (execute h),post h⟩

end M0.Runtime.Kspace.Table.Cursor.Copy
