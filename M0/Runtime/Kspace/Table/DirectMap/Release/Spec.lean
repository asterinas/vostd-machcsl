import M0.Runtime.Kspace.Table.DirectMap.Release.Finish.Spec
import M0.Runtime.Kspace.Table.DirectMap.Release.Scan.Spec

/-! Non-recursive DFS release. Only the slots in the rounded interval
need to contain leaves. Both the table and the return PC are parameters. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
open Cursor.Dfs.Start (Slice)

variable {b : BootConfig} {s t u v : State} {a : PAddr} {d : Nat} {r : Slice} {f : Bytes}

structure Ready (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (r : Slice) (f : Bytes) : Prop
    extends Enter.Ready b s a d r where
  region : Memset.Region b.ram a 4096
  flag : Has s.mem (Unlock.flag b a) 1
  leaves : ∀ i, r.first ≤ i → i < r.stop → Scan.Leaf (Table.Enter.selected f i)

structure Post (b : BootConfig) (s t : State) (a : PAddr) (d : Nat) (r : Slice) : Prop where
  trace : ∃ u v, Enter.Post b s u a d r ∧ Scan.Post u v r.first ∧ Finish.Post b s v t a

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (r : Slice) (f : Bytes) :
    Binary.Contract GF where
  entry := entryPC
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Post b s t a d r⌝ ∗ t.own cpu ∗ block a 4096 f

end M0.Runtime.Kspace.Table.DirectMap.Release
