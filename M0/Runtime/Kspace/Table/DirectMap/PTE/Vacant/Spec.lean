import M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant.Code
import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Spec
import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Spec

/-! The first part of Entry::replace for an untracked mapping
over an invalid entry. The contract permits nonzero invalid PTEs
and any initial count. The halfword addition is modular. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {s t u : State} {b : BootConfig} {d i : Nat} {a limit old : PAddr} {n : BitVec 16}

theorem size : rows.length = 43 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

structure Ready (b : BootConfig) (s : State) (a : PAddr) (d : Nat)
    (limit old : PAddr) (n : BitVec 16) (pa : PAddr := 0)
    (i : Nat := Check.idx limit) (va : PAddr := direct pa) : Prop where
  request : Setup.Ready b s a d limit old pa i va
  absent : old &&& 1 = 0
  occupied : Report.Word s.mem (Slot.pa b a 0) 2 n

def Post (b : BootConfig) (s t : State) (a : PAddr) (d : Nat)
    (limit old : PAddr) (n : BitVec 16) (i : Nat := Check.idx limit) : Prop :=
  ∃ u, Setup.Post s u a d limit old i ∧ Count.Post b u t a (Setup.parent d + 8) n

theorem Post.count (h : Post b s t a d limit old n i) :
    Report.Word t.mem (Slot.pa b a 0) 2 (n+1) := by
  obtain ⟨_,_,out⟩ := h
  exact out.count

theorem Post.absent (h : Post b s t a d limit old n i) :
    Report.Word t.mem (physical (Setup.parent d + 8)) 1 4 := by
  obtain ⟨_,_,out⟩ := h
  exact out.tag

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a : PAddr) (d : Nat)
    (limit old : PAddr) (n : BitVec 16) (i : Nat := Check.idx limit) : Binary.Contract GF where
  entry := Setup.entry
  exitPC := Count.exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t a d limit old n i⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant
