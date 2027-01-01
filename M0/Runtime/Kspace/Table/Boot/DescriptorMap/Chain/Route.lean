import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Start

/-! Predict how many adjacent tables can be filled using the available
cache. The next page size comes from the ordinary OSTD selector. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

open DirectMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

open Install.Series (Span)
open Install.Leaf (cursorBase)
open PadIntegral (Read)
variable {root addr : PAddr} {m o : Memory} {j k : Nat}

variable {c : Chunk}

variable {hist : History}

def proceed (c : Chunk) := decide
  (c.advance.bytes ≠ 0 ∧ (largest c.advance.pa c.advance.va c.advance.bytes).tag = 1)

def last : Nat → Chunk → Chunk
  | 0, c => c
  | n+1, c => if proceed c then last n c.advance else c

def placed : Nat → Chunk → History → History
  | 0, _, h => h
  | n+1, c, h => if proceed c then placed n c.advance (h.push c.advance) else h

theorem Chunk.Valid.next (ok : Chunk.Valid b c) (go : proceed c = true) :
    Chunk.Valid b c.advance := by
  obtain ⟨rest,tag⟩ := of_decide_eq_true go
  exact ok.again rest (Page.tag_injective tag)

theorem canStop (ok : Chunk.Valid b c) (n : Nat) (enough : hist.inv.pending.length = n) :
    let endAt := (last n c).advance
    endAt.bytes = 0 ∨ (placed n c hist).inv.pending = [] ∨
      largest endAt.pa endAt.va endAt.bytes ≠ .base := by
  induction n generalizing c hist with
  | zero => exact .inr (.inl (List.length_eq_zero_iff.mp enough))
  | succ n ih =>
    dsimp only [last,placed]
    by_cases go : proceed c = true
    · rw [ite_eq_left go,ite_eq_left go]
      have credit : 1 ≤ hist.inv.pending.length := by omega
      rw [(Attach.split credit).1,List.length_cons,Nat.succ.injEq] at enough
      exact ih (hist := hist.push c.advance) (ok.next go) enough
    rw [ite_eq_right go,ite_eq_right go]
    by_cases done : c.advance.bytes = 0
    · exact .inl done
    refine .inr (.inr ?_)
    intro base
    apply go
    exact decide_eq_true (And.intro done (congrArg Page.tag base))

/-- The history records the bytes of every populated table. -/
def History.bytes (hist : History) : Nat :=
  (hist.leaves.map (fun entry => entry.2.count * 4096)).sum

theorem History.add (hist : History) (c : Chunk) :
    (hist.push c).bytes = c.count * 4096 + hist.bytes := by
  rw [History.bytes,History.push,List.map_cons,List.sum_cons]
  rfl

structure Exact (b : BootConfig) (c : Chunk) (hist : History) : Prop where
  physical : c.advance.pa.toNat = (base b).toNat + hist.bytes
  virtual : c.advance.va.toNat = (descriptorStart b).toNat + hist.bytes
  length : c.advance.bytes.toNat + hist.bytes = (Descriptor.amount b).toNat

theorem Exact.initial (ok : Chunk.Valid b (Chunk.first b)) (r : FreeRAM) (a : PAddr) :
    Exact b (Chunk.first b) (seed b r a) := by
  have h : (seed b r a).bytes = (Chunk.first b).count * 4096 := by
    rw [seed,History.add,show (History.start (inventory b r a)).bytes = 0 by rfl,Nat.add_zero]
  constructor <;> rw [h]
  · exact ok.addrs.1
  · exact ok.addrs.2.1
  exact ok.addrs.2.2

theorem Exact.more (h : Exact b c hist) (ok : Chunk.Valid b c.advance) :
    Exact b c.advance (hist.push c.advance) := by
  obtain ⟨pa,va,len⟩ := ok.addrs
  obtain ⟨oldPA,oldVA,oldLen⟩ := h
  constructor <;> rw [History.add] <;> omega

theorem Exact.full (h : Exact b c hist) (ok : Chunk.Valid b c) (n : Nat) :
    Exact b (last n c) (placed n c hist) := by
  induction n generalizing c hist with
  | zero => exact h
  | succ n ih =>
    rw [last,placed]
    split
    next go => exact ih (h.more (ok.next go)) (ok.next go)
    exact h


end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
