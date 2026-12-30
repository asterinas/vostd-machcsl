import M0.Runtime.Kspace.Pool.Transfer.Spec
import M0.Runtime.FrameAllocator.Buddy.Shift

/-! The caller uses the pool implementations through two relations
on an abstract allocator state. The model describes all successful
and failed requests, each insertion and the resulting state. The
machine obligations for individual calls are stated separately. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

structure Model (α : Type) where
  src : PAddr
  dst : PAddr
  reserve : Nat
  holds : α → Memory → Prop
  stack : ∀ {x m n}, holds x m → Writes m n initStackPA initStackSize → holds x n
  alloc : α → Nat → Option PAddr → α → Prop
  insert : α → PAddr → Nat → α → Prop

variable {α : Type}

/-- A run of maximum-order local inserts, advancing by 512 MiB. -/
inductive Series (w : Model α) : α → PAddr → Nat → α → Prop
  | done {x a} : Series w x a 0 x
  | step {x y z a n} (one : w.insert x a 17 y)
      (rest : Series w y (a + Buddy.size 17) n z) : Series w x a (n+1) z

/-- The recursion follows the two source-level calls. On the machine
the second call reuses the current frame. -/
inductive Eval (w : Model α) : α → Nat → α → Prop
  | empty {x y k} (miss : w.alloc x k none y) (stop : k < 2) : Eval w x k y
  | pair {x y z u k} (miss : w.alloc x k none y) (more : 2 ≤ k)
      (first : Eval w y (k-1) z) (second : Eval w z (k-1) u) : Eval w x k u
  | small {x y z k a} (hit : w.alloc x k (some a) y) (fits : k < 18)
      (send : w.insert y a k z) : Eval w x k z
  | large {x y z k a} (hit : w.alloc x k (some a) y) (big : 18 ≤ k)
      (aligned : a.toNat % Buddy.chunkBytes k = 0)
      (send : Series w y a (2^(k-17)) z) : Eval w x k z

structure Room (reserve d k : Nat) : Prop where
  aligned : d % 8 = 0
  upper : d ≤ initStackSize
  lower : reserve + 64*(k+1) ≤ d

structure Effect (m n : Memory) (d : Nat) : Prop extends Shape m n where
  keep : ∀ {q len v}, Word m q len v → initStackPA.toNat + d ≤ q.toNat →
    q.toNat + len ≤ initStackPA.toNat + initStackSize → Word n q len v

def Restored (r q : RegMap) :=
  ∀ i ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27], q.get i = r.get i

structure Post (w : Model α) (x : α) (d : Nat) (s t : State) : Prop where
  regs : Restored s.regs t.regs
  effect : Effect s.mem t.mem d
  holds : w.holds x t.mem

structure Allocated (w : Model α) (x : α) (d : Nat) (out : Option PAddr) (s t : State) : Prop
    extends Post w x d s t where
  tag : t.regs.get 10 = if out.isSome then 1 else 0
  addr : ∀ {a}, out = some a → t.regs.get 11 = a

structure Ready (w : Model α) (x : α) (d k : Nat) (s : State) : Prop
    extends Args s w.src w.dst (Stack.addr d) k where
  small : k < 32
  room : Room w.reserve d k
  space : Walk.StackSpace s.mem
  holds : w.holds x s.mem

structure Program [Board] (GF : BundledGFunctors) where
  cpu : CPU
  cfg : MConf
  token : IProp GF
  code : Switch.Code

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def Exec (p : Program GF) (pc : PAddr) (s : State) (pf : PAddr) (t : State) :=
  Binary.path phys p.token p.cpu p.cfg pc (s.own p.cpu) p.code pf (t.own p.cpu)

/-- Instantiation needs actual paths for the chosen pool operations.
The reserve is a lower bound on the stack available to each call. -/
structure Callbacks (p : Program GF) (w : Model α) : Prop where
  code : Transfer.rows ⊆ p.code
  alloc : ∀ {x y k out d s}, w.alloc x k out y → k < 32 →
    w.reserve ≤ d → d ≤ initStackSize → d % 8 = 0 →
    w.holds x s.mem → Walk.StackSpace s.mem → s.regs.get 2 = Stack.addr d →
    s.regs.get 10 = w.src → s.regs.get 11 = ord k →
    ∃ t, Exec p KA.globalAllocChunk s (jumpPc (s.regs.get 1)) t ∧ Allocated w y d out s t
  insert : ∀ {x y k a d s}, w.insert x a k y → k < 18 →
    w.reserve ≤ d → d ≤ initStackSize → d % 8 = 0 →
    w.holds x s.mem → Walk.StackSpace s.mem → Args s w.dst a (Stack.addr d) k →
    ∃ t, Exec p KA.localInsertChunk s (jumpPc (s.regs.get 1)) t ∧ Post w y d s t

def contract (p : Program GF) (w : Model α) (y : α) (d : Nat) (s : State) :
    Binary.Contract GF where
  entry := Transfer.entry
  exitPC := jumpPc (s.regs.get 1)
  code := p.code
  pre := s.own p.cpu
  post := iprop% ∃ t : State, ⌜Post w y d s t⌝ ∗ t.own p.cpu

end M0.Runtime.Kspace.Pool.Transfer.Caller
