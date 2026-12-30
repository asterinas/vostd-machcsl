import M0.Runtime.Kspace.Table.Cursor.New.Pack.Storage
import M0.Runtime.Kspace.Table.Cursor.New.Pack.Client

/-! Recover the eight scalar values to copy to the caller. The
unchecked payloads of inactive guards still have backing memory. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Pack
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Pool.Transfer

set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s t u : State} {a limit : PAddr} {d : Nat} {m m' : Memory}

def atTag (d i : Nat) := sp d + BitVec.ofNat 64 (64 + 16 * i)

structure Payload (m : Memory) (a limit : PAddr) (d : Nat) (w x y z : PAddr) : Prop where
  tags : ∀ i < 4, Read imageBank m (atTag d i) 8 (active limit i)
  first : Read imageBank m (sp d + 72) 8 w
  second : Read imageBank m (sp d + 88) 8 x
  third : Read imageBank m (sp d + 104) 8 y
  fourth : Read imageBank m (sp d + 120) 8 z
  descriptor : (if wide limit then z else y) = Slot.va a 0

theorem zeroTag (layout : Layout d) (space : Walk.StackSpace m) (i : Nat) (hi : i < 4) :
    Read imageBank (install m (vacant d)) (atTag d i) 8 0 := by
  have sep : ((vacant d).map Prod.fst).Pairwise Borrow.disjoint := (array layout).apart
  refine StackStores.read (cells layout space) sep i _ _ ?_
  have bound : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases bound with rfl|rfl|rfl|rfl <;> rfl

theorem tags (layout : Layout d) (space : Walk.StackSpace m) (a limit : PAddr)
    (i : Nat) (hi : i < 4) :
    Read imageBank (filled m d a limit) (atTag d i) 8 (active limit i) := by
  have offsetEq : offset limit = 64 + 16 * selected limit := by unfold offset selected; split <;> rfl
  by_cases hit : i = selected limit
  · rw [active,ite_eq_left hit,hit,atTag,← offsetEq]
    have room : Walk.StackSpace (install m (vacant d)) := fun ok => (clearEdit layout m).has (space ok)
    exact StackStores.read (pairReady layout room a limit) (pairApart layout a limit) 0 _ _
  rw [active,ite_eq_right hit]
  have old := zeroTag layout space i hi
  have va : (physical (atTag d i)).toNat =
      initStackPA.toNat + (d-240 + (64+16 * i)) := (layout.slot (64+16 * i) (by omega) (by omega)).2
  have target : (physical (guardVA d limit)).toNat =
      initStackPA.toNat + (d-240 + offset limit) := (area layout limit).start
  refine ⟨old.1,(pairEdit layout _ a limit).keep old.2 ?_⟩
  unfold apart
  omega

theorem locals (layout : Layout d) (old : Locals m limit d)
    (written : Writes m m' (physical (sp d + 64)) 64) : Locals m' limit d := by
  apply copyLocals old
  intro i al hi v word
  have pos := (layout.slot i al (by omega)).2
  have start : (physical (sp d + 64)).toNat = initStackPA.toNat + (d-240+64) := (array layout).start
  exact written.keep word (.inr (by omega))

theorem payload (layout : Layout d) (space : Walk.StackSpace m) (a limit : PAddr) :
    ∃ w x y z, Payload (filled m d a limit) a limit d w x y z := by
  have room : Walk.StackSpace (install m (vacant d)) := fun ok => (clearEdit layout m).has (space ok)
  have desc : Read imageBank (filled m d a limit) (cell d limit) 8 (Slot.va a 0) :=
    StackStores.read (pairReady layout room a limit) (pairApart layout a limit) 1 _ _
  have data (i : Nat) (al : i % 8 = 0 := by decide) (hi : i+8 ≤ 240 := by decide) :
      ∃ v, Read imageBank (filled m d a limit) (sp d + BitVec.ofNat 64 i) 8 v := by
    have ok := (layout.slot i al hi).1
    obtain ⟨v,word⟩ := (edits layout m a limit).has (space ok.2)
    exact ⟨v,ok.1,word⟩
  obtain ⟨w,first⟩ := data 72
  obtain ⟨x,second⟩ := data 88
  obtain ⟨y,third⟩ := data 104
  obtain ⟨z,fourth⟩ := data 120
  refine ⟨w,x,y,z,tags layout space a limit,first,second,third,fourth,?_⟩
  unfold cell offset at desc
  split at desc
  · rw [ite_eq_left (by assumption)]
    exact congrArg Prod.fst (Option.some.inj (fourth.2.symm.trans desc.2))
  rw [ite_eq_right (by assumption)]
  exact congrArg Prod.fst (Option.some.inj (third.2.symm.trans desc.2))

end M0.Runtime.Kspace.Table.Cursor.New.Pack
