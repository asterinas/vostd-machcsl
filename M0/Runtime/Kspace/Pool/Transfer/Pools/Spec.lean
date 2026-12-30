import M0.Runtime.Kspace.Pool.Transfer.Caller.Spec
import M0.Runtime.Kspace.Pool.Serve.Spec
import M0.Runtime.Kspace.Pool.Local.Boot
import M0.Runtime.Kspace.Pool.Local.Update

/-! The allocator state visible to the transfer caller. A successful
global call hands off one block or a consecutive run of order-17
blocks. The pending state makes the handoff linear. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)

structure Pending where
  addr : PAddr
  order : Nat
  count : Nat

structure View where
  g : Model
  l : Model
  pending : Option Pending

def initial (g : Model) : View := ⟨g,Local.empty g.source,none⟩

def after (x : View) (req : Nat) : View :=
  let g := Serve.current x.g req
  let pending := if Serve.granted x.g req then
    some (Pending.mk (Serve.block x.g req) (min req 17) (2^(req-17))) else none
  ⟨g,{x.l with source := g.source},pending⟩

def credit (x : View) (a : PAddr) (k : Nat) : View :=
  let pending := match x.pending with
    | some ⟨_,_,n+2⟩ => some (Pending.mk (a + Buddy.size 17) 17 (n+1))
    | _ => none
  ⟨Local.advance x.g x.l k,Local.credit x.l a k,pending⟩

def alloc (x : View) (req : Nat) (out : Option PAddr) (y : View) : Prop :=
  x.pending = none ∧
  out = (if Serve.granted x.g req then some (Serve.block x.g req) else none) ∧
  (Serve.granted x.g req →
    x.g.source.toNat + (GlobalSearch.selected x.g req - req) ≤ 2^63-1) ∧
  y = after x req

def insert (x : View) (a : PAddr) (k : Nat) (y : View) : Prop :=
  (∃ n, x.pending = some ⟨a,k,n+1⟩) ∧
  (k ≠ 17 → Buddy.buddyAddr a k ∉ x.l.heads k) ∧
  (x.l.tag k = 0 → x.l.source.toNat < 2^63-1) ∧ y = credit x a k

structure Heap where
  holds : View → Memory → Prop
  stack : ∀ {x m n}, holds x m → Writes m n initStackPA initStackSize → holds x n

def model (h : Heap) : Caller.Model View where
  src := Buddy.set
  dst := Local.primary
  reserve := 240
  holds := h.holds
  stack := h.stack
  alloc := alloc
  insert := insert

end M0.Runtime.Kspace.Pool.Transfer.Pools
