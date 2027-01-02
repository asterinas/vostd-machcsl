import M0.Runtime.Kspace.Table.Boot.Linear.Fill.DropLink
import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Effect

/-! After DFS release, the caller checks the four cursor tags before
building the descriptor range. All recursive frames use stack space
below the caller. Unlock stores change only the flag byte. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

open Report (Word)
variable {u : State} {x : BitVec 32} {m n : Memory} {child : PAddr}

variable {allow : PAddr → Prop}

def cleanupRows := DirectMap.Empty.rows ++ DirectMap.Next.rows

structure Resumed (b : BootConfig) (t z : State) (a word : PAddr) (allow : PAddr → Prop) : Prop
    extends DescriptorCall b t z a word (count b + 1) where
  retains : ∀ {img xs balance owner}, (∀ c, allow c → c ∉ xs) →
    Stock img b t.mem xs balance word owner → Stock img b z.mem xs balance word owner
  trace : ∃ v w, DirectMap.Empty.Post v w ∧
    DirectMap.Next.Post w z cursorDepth (FrameMeta.trackedStart b) ∧
    savedBounds w = savedBounds t

theorem Resumed.fields (out : Resumed b t z a word allow) (p : Plan b) : DescriptorFields b t z :=
  out.toDescriptorCall.fields p

theorem preserveIdle (edit : DirectMap.Release.Branch.Edits b cursorDepth allow m n)
    (p : Plan b) (old : IdleChild b m child) : IdleChild b n child := by
  induction edit with
  | push write below => exact old.below p write (Nat.le_trans below (by decide +kernel))
  | unlock frame write clear _ => exact old.unlock p frame write clear
  | seq _ _ first last => exact last (first old)

theorem preserveStock {owner : PAddr} {xs : List PAddr} {balance : PAddr}
    (edit : DirectMap.Release.Branch.Edits b cursorDepth allow m n) (p : Plan b)
    (apart : ∀ c, allow c → c ∉ xs) (old : Stock img b m xs balance word owner) :
    Stock img b n xs balance word owner := by
  induction edit with
  | push write below => exact old.stack p write (Nat.le_trans below (by decide +kernel))
  | unlock frame write _ ok =>
    have pos := Unlock.flag_nat frame p
    exact old.descriptor p frame (apart _ ok) write (by omega) (by omega)
  | seq _ _ first last => exact last (first old)

theorem preserveCount {value : BitVec 16} (edit : DirectMap.Release.Branch.Edits b cursorDepth allow m n)
    (p : Plan b) (frame : Slot.Frame b child)
    (old : Word m (Slot.pa b child 0) 2 value) :
    Word n (Slot.pa b child 0) 2 value := by
  induction edit with
  | push write below =>
    have hi := Nat.le_trans Cursor.Dfs.Root.stackBelow (frame.afterDataAt p 0 (by decide))
    exact write.keep old (.inl (Nat.le_trans below (Nat.le_trans (by decide +kernel) hi)))
  | @unlock _ _ addr other write _ _ =>
    apply write.keep old
    by_cases eq : addr = child
    · subst addr
      have pos := Unlock.flag_nat frame p
      exact .inr (by omega)
    have sep := Table.Loop.released p frame other eq
    unfold apart at sep ⊢
    omega
  | seq _ _ first last => exact last (first old)

theorem preserveISA (edit : DirectMap.Release.Branch.Edits b cursorDepth allow m n)
    (p : Plan b) (old : PTE.Encode.ISA m word b.harts) :
    PTE.Encode.ISA n word b.harts := by
  induction edit with
  | push write below => exact old.stack write (Nat.le_trans below (by decide +kernel))
  | unlock frame write _ _ => exact old.release p frame write
  | seq _ _ first last => exact last (first old)

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
