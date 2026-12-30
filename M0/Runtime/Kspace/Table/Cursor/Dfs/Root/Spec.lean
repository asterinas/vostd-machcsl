import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Code
import M0.Runtime.Kspace.Table.Cursor.Dfs.Empty.Spec
import M0.Runtime.Kspace.Table.Cursor.Dfs.Read.Table
import M0.Runtime.Kspace.Table.Cursor.Dfs.Descend.Client

/-! The walker visits the populated high half of the table. At
position i, only earlier children in the requested interval have
been locked. All other memory outside the two stack slots is stable. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Root
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open Replenish.Cycle (Output RootPage)
open Start (Slice)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {b : BootConfig} {a z q : PAddr} {pool : FreeRAM} {out : Output}
    {page : RootPage b a pool out} {r : Slice} {d i n : Nat}
    {s t u v w : State} {j k : Fin 256} {m m' : Memory}

def slot (j : Fin 256) := 256 + j.val

def touched (r : Slice) (i : Nat) (j : Fin 256) := r.first ≤ slot j ∧ slot j < i

def field (b : BootConfig) (a : PAddr) := Slot.pa b a 0 + 4

structure Away (b : BootConfig) (d : Nat) (a q : PAddr) (n : Nat) : Prop where
  lock : apart (field b a) 4 q n
  spill : apart (physical (Start.sp d + 16)) 8 q n
  callee : apart (physical (Start.sp (d-128))) 128 q n

structure Ready (s u : State) (d : Nat) (r : Slice) (page : RootPage b a pool out) : Prop where
  start : Start.Ready b s a d r
  post : Start.Post b s u a d r
  fourth : r.depth = .fourth
  high : 256 ≤ r.first
  bound : r.base.toNat + r.stop * r.depth.width < 2^64
  depth : 256 ≤ d
  region : Memset.Region b.ram a 4096
  nodes : ∀ j, Cursor.Node b u.mem (page.child j) 3

structure Trace (old m : Memory) (d : Nat) (r : Slice)
    (page : RootPage b a pool out) (i : Nat) : Prop where
  space : Walk.StackSpace m
  keep : ∀ {q n x}, Word old q n x →
    (∀ j, touched r i j → Away b d (page.child j) q n) → Word m q n x
  locks : ∀ j, touched r i j →
    ∃ x : BitVec 32, Word old (field b (page.child j)) 4 x ∧ x &&& 255 = 0 ∧
      Word m (field b (page.child j)) 4 (x ^^^ 1)

structure Live (u t : State) (d : Nat) (r : Slice) (page : RootPage b a pool out) (i : Nat) : Prop where
  regs : ∀ k ∈ [2,3,4,8,9,18,19,21,27], t.regs.get k = u.regs.get k
  trace : Trace u.mem t.mem d r page i

structure Post (s u t : State) (d : Nat) (r : Slice) (page : RootPage b a pool out) : Prop
    extends Empty.Restored s t where
  trace : Trace u.mem t.mem d r page r.stop

def owned [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (real : BootImage) (a : PAddr) (out : Output) : IProp GF :=
  iprop(block a 4096 out.page ∗ Cached.assets real out.cache)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (real : BootImage) (s u : State) (d : Nat) (r : Slice)
    (page : RootPage b a pool out) : Binary.Contract GF where
  entry := entry
  exitPC := Empty.exitPC s
  code := rows
  pre := iprop(u.own cpu ∗ owned real a out)
  post := iprop% ∃ t : State, ⌜Post s u t d r page⌝ ∗ t.own cpu ∗ owned real a out

end M0.Runtime.Kspace.Table.Cursor.Dfs.Root
