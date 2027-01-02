import M0.Runtime.Kspace.Table.DirectMap.Invoke.Next.Spec

/-! An iteration selects the largest supported page fitting the
remaining byte count and both addresses. Physical and virtual
addresses are independent. Only the virtual wrap branch is excluded. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {s t : State} {d : Nat} {pa va n : PAddr} {l k q : Page}

def Page.mask (l : Page) (pa va : PAddr) := (l.word + (-1)) &&& (va ||| pa)

def Page.Fits (l : Page) (pa va n : PAddr) : Prop :=
  n.ult l.word = false ∧ l.mask pa va = 0

instance : Decidable (l.Fits pa va n) := by unfold Page.Fits; infer_instance

theorem Page.low (l : Page) (x : PAddr) :
    ((l.word + (-1)) &&& x).toNat = x.toNat % l.width := by
  cases l with
  | large level => exact level.mask x
  | base =>
    rw [BitVec.toNat_and,Nat.and_comm]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 12

theorem Page.fits_iff : l.Fits pa va n ↔
    l.width ≤ n.toNat ∧ pa.toNat % l.width = 0 ∧ va.toNat % l.width = 0 := by
  have z (x : PAddr) : (l.word + (-1)) &&& x = 0#64 ↔ x.toNat % l.width = 0 := by
    rw [← l.low x]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  rw [Page.Fits,Page.mask,Bool.eq_false_iff,Ne,BitVec.ult_iff_toNat_lt,l.bytes,
    Nat.not_lt,BitVec.and_or_distrib_left,show (0 : PAddr) = 0#64 by rfl,
    BitVec.or_eq_zero_iff,z,z]
  exact and_congr_right fun _ => and_comm

inductive Down : Page → Page → Prop
  | fourth : Down (.large .fourth) (.large .third)
  | third : Down (.large .third) (.large .second)
  | second : Down (.large .second) .base

theorem Down.tag (step : Down l k) : l.tag + (-1) = k.tag := by
  cases step <;> decide +kernel

inductive Picks (pa va n : PAddr) : Page → Page → Prop
  | accept {l : Page} (fit : Page.Fits l pa va n) : Picks pa va n l l
  | retry {l k q : Page} (miss : ¬ l.Fits pa va n) (step : Down l k)
      (tail : Picks pa va n k q) : Picks pa va n l q

def largest (pa va n : PAddr) : Page :=
  if (Page.large .fourth).Fits pa va n then .large .fourth else
  if (Page.large .third).Fits pa va n then .large .third else
  if (Page.large .second).Fits pa va n then .large .second else .base

theorem picks (base : Page.base.Fits pa va n) :
    Picks pa va n (.large .fourth) (largest pa va n) := by
  unfold largest
  split
  · exact .accept (by assumption)
  apply Picks.retry (by assumption) Down.fourth
  split
  · exact .accept (by assumption)
  apply Picks.retry (by assumption) Down.third
  split
  · exact .accept (by assumption)
  exact .retry (by assumption) .second (.accept base)

theorem largest_fits (base : Page.base.Fits pa va n) : (largest pa va n).Fits pa va n := by
  unfold largest
  split <;> first | assumption | split <;> first | assumption | split <;> assumption

theorem largest_maximal (ok : l.Fits pa va n) : l.width ≤ (largest pa va n).width := by
  unfold largest
  cases l with
  | base => repeat' first | decide +kernel | split
  | large level =>
    cases level <;> simp only [ite_eq_left ok] <;> repeat' first | decide +kernel | split

/-- The iterator preserves the descriptor interval in s1/s2 and the root in s0. -/
def savedBounds (s : State) := (s.regs.get 9, s.regs.get 18, s.regs.get 8)

namespace Choose

structure ReadyAt (c : Mapper) (s : State) (d : Nat) (pa va n : PAddr) : Prop where
  room : Cursor.Room d
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Stack.addr d
  address : s.regs.get 10 = pa
  size : s.regs.get (Mapper.len c) = n
  target : s.regs.get (Mapper.virt c) = va
  stride : s.regs.get (Mapper.step c) = 4096
  flags : s.regs.get (Mapper.flags c) = (Mapper.attributes c).setWidth 64
  kind : s.regs.get (Mapper.kind c) = 2
  present : s.regs.get (Mapper.present c) = 1

abbrev Ready := ReadyAt .linear

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (c : Mapper) (s : State) (d : Nat) (pa va n : PAddr) : Binary.Contract GF where
  entry := Mapper.choosePC c
  exitPC := Mapper.advancePC c
  code := Mapper.selectRows c
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Invoke.Next.ReadyAt c t d pa va n (largest pa va n) ∧
    t.mem = s.mem ∧ t.regs.get 3 = s.regs.get 3 ∧ savedBounds t = savedBounds s⌝ ∗ t.own cpu

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) := contractAt (GF := GF) cpu .linear

end Choose
end M0.Runtime.Kspace.Table.DirectMap
