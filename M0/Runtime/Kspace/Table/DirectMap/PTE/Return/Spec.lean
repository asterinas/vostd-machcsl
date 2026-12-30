import M0.Runtime.Kspace.Table.DirectMap.PTE.Write
import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Frame
import M0.Runtime.Metadata.Callee.Epilogue

/-! Entry::replace restores its three saved registers and the original
SP. Neither the caller's recorded result nor any other memory changes. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Return
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old : PAddr}
    {d k : Nat} {n : BitVec 16}

variable {w x : State} {r : RegMap} {word : PAddr} {i : Nat}
open Setup (sp parent slots)

def entry := Write.exitPC
def past := rv_pc% KA.pteReplace [206]
def sites := rv_sites% KA.tableInstallSnapshot [entry,past]
def rows := code sites

theorem size : rows.length = 5 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

structure Ready (s : State) (r : RegMap) (d : Nat) : Prop where
  layout : Setup.Layout d
  stack : s.regs.get 2 = sp d
  caller : r.get 2 = parent d
  saved : Setup.Saved d r s.mem

structure Post (s t : State) (r : RegMap) : Prop where
  mem : t.mem = s.mem
  regs : ∀ k : BitVec 5, t.regs.get k = if k ∈ [1,2,8,9] then r.get k else s.regs.get k

theorem link (prior : Replace.Post s u a d limit old) : jumpPc (u.regs.get 1) = Replace.returnPC := by
  rw [prior.ra]
  decide +kernel

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (r : RegMap) : Binary.Contract GF :=
  Segment.contract cpu entry (jumpPc (r.get 1)) sites s (fun t => Post s t r)

end M0.Runtime.Kspace.Table.DirectMap.PTE.Return
