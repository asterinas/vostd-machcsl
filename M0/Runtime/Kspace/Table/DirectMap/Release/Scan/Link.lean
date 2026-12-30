import M0.Runtime.Kspace.Table.DirectMap.Release.Scan.Proof
import M0.Runtime.Program

/-! Iterate the same ELF sites over an arbitrary nonempty interval.
Each load returns ownership of the same table to the next iteration. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Scan
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s : State} {bank : RamBank} {a : PAddr} {f : Bytes} {n lo : Nat}
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (access : Mapped.Access cpu cfg K) (ram : bank.Within machine.ram)
include hc access ram

theorem runRange (region : Memset.Region bank a 4096) (args : Args s a n lo)
    (pos : lo < n) (hi : n ≤ 512)
    (leaves : ∀ i, lo ≤ i → i < n → Leaf (Table.Enter.selected f i)) :
    ∃ t, Binary.path phys K cpu cfg startPC iprop(s.own cpu ∗ block a 4096 f)
      (code body) finishPC iprop(t.own cpu ∗ block a 4096 f) ∧ Post s t lo := by
  induction n generalizing s with
  | zero => omega
  | succ j ih =>
    have trace := step region args (Nat.le_of_lt_succ pos) hi
      (leaves j (Nat.le_of_lt_succ pos) (Nat.lt_succ_self _))
    have out := advanced s a (Table.Enter.selected f j) j
    by_cases last : lo = j
    · rw [ite_eq_left last] at trace
      rw [last]
      exact ⟨_,Table.Enter.lendPath cpu hc access ram trace,out⟩
    rw [ite_eq_right last] at trace
    have lower : lo < j := by omega
    obtain ⟨t,path,result⟩ := ih (nextArgs args lower (Table.Enter.selected f j)) lower
      (by omega) (fun i h ilt => leaves i h (Nat.lt_succ_of_lt ilt))
    refine ⟨t,?_,result.count,fun k hk => (result.keeps k hk).trans (out.keeps k hk),
      result.mem.trans out.mem⟩
    have first := Table.Enter.lendPath cpu hc access ram trace
    exact Replay.Program.embedTransition (first.append path)
      fun _ hit => (List.mem_append.mp hit).elim id id

theorem run (region : Memset.Region bank a 4096) (args : Args s a n)
    (pos : 0 < n) (hi : n ≤ 512) (leaves : Leaves f n) :
    ∃ t, Binary.path phys K cpu cfg startPC iprop(s.own cpu ∗ block a 4096 f)
      (code body) finishPC iprop(t.own cpu ∗ block a 4096 f) ∧ Post s t :=
  runRange cpu hc access ram region args pos hi (fun i _ => leaves i)

theorem valid (region : Memset.Region bank a 4096) (args : Args s a n lo)
    (pos : lo < n) (hi : n ≤ 512)
    (leaves : ∀ i, lo ≤ i → i < n → Leaf (Table.Enter.selected f i)) :
    (contract (GF := GF) cpu s a f lo).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := runRange cpu hc access ram region args pos hi leaves
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Table.DirectMap.Release.Scan
