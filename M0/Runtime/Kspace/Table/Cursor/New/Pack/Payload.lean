import M0.Runtime.Kspace.Table.Cursor.New.Pack.Storage
import M0.Runtime.Kspace.Table.Cursor.New.Pack.Client

/-! Recover the eight scalar values to copy to the caller. The
unchecked payloads of ing.taguards still have backing memory. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Pack
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Pool.Transfer

set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s t u : State} {a source hi : PAddr} {g : Guard} {d : Nat} {m m' : Memory}

structure Payload (m : Memory) (a : PAddr) (g : Guard) (d : Nat) (w x y z : PAddr) : Prop where
  tags : ∀ i < 4, Read imageBank m (atTag d i) 8 (g.tag i)
  first : Read imageBank m (sp d + 72) 8 w
  second : Read imageBank m (sp d + 88) 8 x
  third : Read imageBank m (sp d + 104) 8 y
  fourth : Read imageBank m (sp d + 120) 8 z
  descriptor : [w,x,y,z][g.index]? = some (Slot.va a 0)

theorem tags (layout : Layout d) (space : Walk.StackSpace m) (a : PAddr) (g : Guard)
    (i : Nat) (hi : i < 4) :
    Read imageBank (filled m d a g) (atTag d i) 8 (g.tag i) := by
  by_cases hit : i = g.index
  · rw [Guard.tag,ite_eq_left hit,hit,atTag]
    have room : Walk.StackSpace (install m (vacant d)) := fun ok => (clearEdit layout m).has (space ok)
    exact StackStores.read (pairReady layout room a g) (pairApart layout a g) 0 _ _
  rw [Guard.tag,ite_eq_right hit]
  have old := zeroTag layout space i hi
  have va : (physical (atTag d i)).toNat =
      initStackPA.toNat + (d-240 + (64+16 * i)) := (layout.slot (64+16 * i) (by omega) (by omega)).2
  have target : (physical (guardVA d g)).toNat =
      initStackPA.toNat + (d-240 + offset g) := (area layout g).start
  refine ⟨old.1,(pairEdit layout _ a g).keep old.2 ?_⟩
  unfold offset at target
  unfold apart
  omega

theorem locals (layout : Layout d) (old : FrameArgs m d source hi)
    (written : Writes m m' (physical (sp d + 64)) 64) : FrameArgs m' d source hi := by
  apply copyLocals old
  intro i al hi v word
  have pos := (layout.slot i al (by omega)).2
  have start : (physical (sp d + 64)).toNat = initStackPA.toNat + (d-240+64) := (array layout).start
  exact written.keep word (.inr (by omega))

theorem payload (layout : Layout d) (space : Walk.StackSpace m) (a : PAddr) (g : Guard) :
    ∃ w x y z, Payload (filled m d a g) a g d w x y z := by
  have room : Walk.StackSpace (install m (vacant d)) := fun ok => (clearEdit layout m).has (space ok)
  have desc : Read imageBank (filled m d a g) (cell d g) 8 (Slot.va a 0) :=
    StackStores.read (pairReady layout room a g) (pairApart layout a g) 1 _ _
  have data (i : Nat) (al : i % 8 = 0 := by decide) (hi : i+8 ≤ 240 := by decide) :
      ∃ v, Read imageBank (filled m d a g) (sp d + BitVec.ofNat 64 i) 8 v := by
    have ok := (layout.slot i al hi).1
    obtain ⟨v,word⟩ := (edits layout m a g).has (space ok.2)
    exact ⟨v,ok.1,word⟩
  obtain ⟨w,first⟩ := data 72
  obtain ⟨x,second⟩ := data 88
  obtain ⟨y,third⟩ := data 104
  obtain ⟨z,fourth⟩ := data 120
  refine ⟨w,x,y,z,tags layout space a g,first,second,third,fourth,?_⟩
  rcases g.cases with rfl|rfl|rfl|rfl
  · exact congrArg some (congrArg Prod.fst (Option.some.inj (first.2.symm.trans desc.2)))
  · exact congrArg some (congrArg Prod.fst (Option.some.inj (second.2.symm.trans desc.2)))
  · exact congrArg some (congrArg Prod.fst (Option.some.inj (third.2.symm.trans desc.2)))
  exact congrArg some (congrArg Prod.fst (Option.some.inj (fourth.2.symm.trans desc.2)))

end M0.Runtime.Kspace.Table.Cursor.New.Pack
