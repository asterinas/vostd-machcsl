import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Waiting.Spec
import M0.Runtime.Kspace.Table.Boot.Linear.PackedState
import M0.Runtime.Kspace.Table.Boot.Linear.Restore
import M0.Runtime.Kspace.Table.Boot.Linear.Second
import M0.Runtime.Kspace.Table.Cursor.Child.Request

/-! A cache hit can fill a missing child during cursor construction.
The active descriptor, page-table slot and next cached frame are
independent of the descriptor interval and of the caller's depth. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear
open Cursor.Child (arg refPtr)
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {owner : PAddr}
variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {x : BitVec 32} {l : BitVec 8} {rank : PAddr} {i d : Nat} {xs : List PAddr}

def serveRows := code AllocEntry.allocate ++ Cache.Request.rows
def claimRows := serveRows ++ encodeRows
def publishRows := AllocEntry.installRows ++ AllocEntry.leaveRows
def rows := claimRows ++ publishRows

def installed (i : Nat) (fresh : PAddr) :=
  AllocEntry.Install.updated (fun _ => 0) i (Encode.encoded fresh 0)

/-- Resource facts at a call boundary. A cache hit consumes the
last slot, leaving xs intact. -/
structure Inputs (img : Image) (b : BootConfig) (owner : PAddr) (s : State)
    (a fresh old word : PAddr) (xs : List PAddr) : Prop where
  gp : s.regs.get 3 = KA.cpuLocal
  parent : Memset.Region b.ram a 4096
  region : Memset.Region b.ram fresh 4096
  stock : Stock img b s.mem (xs ++ [fresh]) old word owner
  away : a ∉ xs ++ [fresh]
  spent : fresh ∉ xs

theorem Inputs.distinct (h : Inputs img b owner s a fresh old word xs) : fresh ≠ a := by
  intro eq
  exact h.away (List.mem_append_right _ (by rw [eq]; exact .head _))

/-- The same call is possible with a newly acquired or inherited
guard. Only the level read by alloc_entry and s4's countdown differ. -/
structure Request (b : BootConfig) (s u : State) (a : PAddr) (l : BitVec 8) (rank : PAddr)
    (d : Nat) (source hi : PAddr) (i : Nat) : Prop where
  bound : i < 512
  trace : ∃ c, Cursor.Child.SentAt b s c a l rank d source hi i ∧
    AllocEntry.Indirect b c a (Cursor.Child.depth d) (arg d) (refPtr d) 0 l ∧
    u = AllocEntry.tested c (Cursor.Child.depth d) a l 0 (arg d) (refPtr d)

theorem Request.ofFirst (p : Plan b)
    (request : Cursor.Child.Requested b s u a limit x d source lo hi i) :
    Request b s u a (Cursor.Lock.byteLevel limit) 2 d source hi i := by
  obtain ⟨c,sent,call,rfl⟩ := request.trace
  exact ⟨request.origin.bound,c,Cursor.Child.Sent.toAt request.origin sent p,call,rfl⟩

theorem Request.layout (h : Request b s u a l rank d source hi i) : Cursor.New.Layout d := by
  obtain ⟨_,sent,_⟩ := h.trace
  exact sent.layout

theorem Request.frame (h : Request b s u a l rank d source hi i) : Slot.Frame b a := by
  obtain ⟨_,_,call,_⟩ := h.trace
  exact call.frame

/-- A callback can be issued from Cursor::new or CursorMut::map.
The caller supplies a copied entry followed by the guard reference,
which can be at a noncontiguous address in the caller's frame. -/
structure Invocation (img : Image) (b : BootConfig) (owner : PAddr) (c : State)
    (a fresh old word : PAddr) (l : BitVec 8) (n : BitVec 16)
    (d : Nat) (sp ref : PAddr) (i : Nat) (xs : List PAddr) : Prop
    extends Inputs img b owner c a fresh old word xs where
  site : CallbackSite d sp
  call : AllocEntry.Indirect b c a d sp ref 0 l
  held : Cursor.Lock.HeldAt b c.mem a l
  count : Word c.mem (Slot.pa b a 0) 2 n
  index : PadIntegral.Read imageBank c.mem (sp+16) 8 (Table.Enter.ord i)
  bound : i < 512
  low : (physical sp).toNat + 24 ≤ (physical ref).toNat
  high : (physical ref).toNat + 8 ≤ initStackPA.toNat + initStackSize

abbrev Hit (img : Image) (b : BootConfig) (c v : State)
    (a fresh old : PAddr) (l : BitVec 8) (d : Nat) (sp ref : PAddr) (xs : List PAddr) :=
  Served b (dispatchedAt img c d a sp ref l) v d xs fresh old l

structure Prepared (img : Image) (b : BootConfig) (c t : State)
    (a fresh old : PAddr) (l : BitVec 8) (n : BitVec 16)
    (d : Nat) (sp ref : PAddr) (i : Nat) (xs : List PAddr) : Prop where
  trace : ∃ v, Hit img b c v a fresh old l d sp ref xs ∧
    AllocEntry.Success.Packed b v t fresh d l
  input : AllocEntry.Install.InputAt b t a sp ref i (Encode.encoded fresh 0) n

/-- Only the freshly claimed descriptor acquires new metadata. The
parent's two-byte count can change without touching any lock field. -/
def KeepsLocks (b : BootConfig) (m n : Memory) (fresh : PAddr) : Prop :=
  ∀ {addr level}, fresh ≠ addr → Cursor.Lock.HeldAt b m addr level → Cursor.Lock.HeldAt b n addr level

structure Preserved (b : BootConfig) (m n : Memory) (a fresh : PAddr) (d : Nat) : Prop where
  upper : ∀ {q k val}, Word m q k val → initStackPA.toNat + d ≤ q.toNat →
    q.toNat + k ≤ initStackPA.toNat + initStackSize → Word n q k val
  idle : KeepsIdle b m n a fresh

structure Completion (img : Image) (b : BootConfig) (owner : PAddr) (c z : State)
    (a fresh old word : PAddr) (l : BitVec 8) (n : BitVec 16)
    (d : Nat) (sp ref : PAddr) (xs : List PAddr) : Prop where
  trace : ∃ y, CallbackReturnAt c y fresh d sp ∧ z = AllocEntry.returned c.regs y
  guard : PadIntegral.Read imageBank z.mem ref 8 (Slot.va a 0)
  parent : Cursor.Lock.HeldAt b z.mem a l
  count : Word z.mem (Slot.pa b a 0) 2 (n+1)
  claim : ClaimedChild b z.mem fresh l
  stock : Stock img b z.mem xs (old-4096) word owner
  debit : (old-4096).toNat + 4096 = old.toNat
  locks : KeepsLocks b c.mem z.mem fresh
  idle : KeepsIdle b c.mem z.mem a fresh

/-- The callee publishes one pointer and returns the new guard
while the parent guard remains in the caller's frame. -/
structure Returned (img : Image) (b : BootConfig) (owner : PAddr) (s z : State)
    (a fresh old word : PAddr) (l : BitVec 8) (rank : PAddr) (d : Nat) (source hi : PAddr) (xs : List PAddr) : Prop where
  stack : z.regs.get 2 = Cursor.New.sp d
  ra : z.regs.get 1 = Cursor.Child.afterPC
  tag : z.regs.get 10 = 1
  ptr : z.regs.get 11 = Slot.va fresh 0
  rank : z.regs.get 20 = rank
  descriptor : z.regs.get 22 = Slot.va a 0
  kept : ∀ k : BitVec 5, k ∈ [3,8,9,18,19,21,23,24,25,26,27] → z.regs.get k = s.regs.get k
  parent : Cursor.Lock.HeldAt b z.mem a l
  count : Word z.mem (Slot.pa b a 0) 2 1
  claim : ClaimedChild b z.mem fresh l
  stock : Stock img b z.mem xs (old-4096) word owner
  debit : (old-4096).toNat + 4096 = old.toNat
  space : Walk.StackSpace z.mem
  locals : Cursor.New.FrameArgs z.mem d source hi
  guard : PadIntegral.Read imageBank z.mem (refPtr d) 8 (Slot.va a 0)
  saved : ∀ {r}, Callee.Frame.Saved Cursor.New.sizeBytes (Cursor.New.sp d) r s.mem →
    Callee.Frame.Saved Cursor.New.sizeBytes (Cursor.New.sp d) r z.mem
  keep : Preserved b s.mem z.mem a fresh d

/-- The caller owns both the blank parent table and a pool containing
the cached frame. The callee returns both tables and the depleted pool. -/
def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (real : BootImage) (pool : FreeRAM) (img : Image) (b : BootConfig) (owner : PAddr) (s u : State)
    (a fresh old word : PAddr) (l : BitVec 8) (rank : PAddr) (d i : Nat) (source hi : PAddr)
    (xs : List PAddr) : Binary.Contract GF where
  entry := AllocEntry.allocatePC
  exitPC := Cursor.Child.afterPC
  code := rows
  pre := iprop(u.own cpu ∗ block a 4096 (fun _ => 0) ∗ real.pool pool.free)
  post := iprop% ∃ z : State, ⌜Returned img b owner s z a fresh old word l rank d source hi xs⌝ ∗
    z.own cpu ∗ block a 4096 (installed i fresh) ∗ block fresh 4096 (fun _ => 0) ∗
    real.pool (pool.takeRange fresh 4096).free

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
