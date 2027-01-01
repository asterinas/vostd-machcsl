import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Code
import M0.Runtime.Kspace.Table.DirectMap.Replace.Preserve
import M0.Runtime.Kspace.Table.DirectMap.Invoke.Area
import M0.Runtime.Kspace.Table.AllocEntry.Read

/-! Inspect the untracked mapping item and check that the level in
its guard agrees with the request. No old PTE bits are tested until
after this check. The virtual cursor, physical page and slot are
independent inputs. The original request remains in the caller frame. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {b : BootConfig} {d n : Nat} {l : Page} {a guard pte idx : PAddr} {m : Memory}

variable {old pa va : PAddr} {i : Nat}

def depth (d : Nat) := d - 304
def sp (d : Nat) := Stack.addr (depth d)
def parent (d : Nat) := Stack.addr (Replace.depth d)
def slots : Saves := [(1,40),(8,32),(9,24)]
def Saved (d : Nat) (r : RegMap) (m : Memory) : Prop :=
  ∀ c ∈ slots, Read imageBank m (sp d + c.2.signExtend 64) 8 (r.get c.1)

structure Ready (b : BootConfig) (s : State) (a : PAddr) (d : Nat)
    (l : Page) (old : PAddr) (pa : PAddr)
    (i : Nat) (va : PAddr) (exec : Bool := false) : Prop where
  room : Cursor.Room d
  lower : 304 ≤ d
  stack : s.regs.get 2 = parent d
  result : s.regs.get 10 = parent d + 8
  entryPtr : s.regs.get 11 = parent d + 24
  item : s.regs.get 12 = Stack.addr d + 208
  space : Walk.StackSpace s.mem
  record : Replace.Pass.Record s.mem (Replace.depth d) (Check.guardAt l d) old
    (Table.Enter.ord i)
  descriptor : Read imageBank s.mem (Check.guardAt l d + 8) 8 (Slot.va a 0)
  request : Enter.RequestFor s.mem d l pa exec
  frame : Slot.Frame b a
  level : Word s.mem (Slot.pa b a 0 + 3) 1 (l.level)

theorem fromReplace {limit : PAddr} (room : Cursor.Room d) (lower : 304 ≤ d)
    (post : Replace.Post s t a d limit old va i) (request : Enter.Request t.mem d limit pa)
    (held : Cursor.Lock.Held b t.mem a limit) :
    Ready b t a d (.large (first limit)) old pa i va := by
  refine ⟨room,lower,post.stack,post.result,post.entryPtr,post.item,post.space,?_,
    (Check.Guard.ofObject post.object).descriptor,request,held.frame,?_⟩
  · rw [Check.firstGuard]; exact post.record
  rw [show (Page.large (first limit)).level = Cursor.Lock.byteLevel limit by
    unfold first Cursor.Lock.byteLevel Cursor.level; split <;> rfl]
  exact held.level

structure Post (s t : State) (a : PAddr) (d : Nat) (l : Page) (old : PAddr)
    (i : Nat) : Prop where
  lower : 304 ≤ d
  stack : t.regs.get 2 = sp d
  entryPtr : t.regs.get 8 = parent d + 24
  guard : t.regs.get 9 = Check.guardAt l d + 8
  result : t.regs.get 10 = parent d + 8
  present : t.regs.get 11 = 1
  item : t.regs.get 12 = Stack.addr d + 208
  tag : t.regs.get 13 = 1
  kind : t.regs.get 14 = 1
  descriptor : t.regs.get 15 = Slot.va a 0
  level : t.regs.get 16 = l.tag
  keeps : ∀ k : BitVec 5, k ∉ [2,5,6,8,9,11,13,14,15,16,17] → t.regs.get k = s.regs.get k
  space : Walk.StackSpace t.mem
  saved : Saved d s.regs t.mem
  record : Replace.Pass.Record t.mem (Replace.depth d) (Check.guardAt l d) old
    (Table.Enter.ord i)
  writes : Writes s.mem t.mem (physical (sp d)) 48

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (d : Nat) (l : Page) (old : PAddr)
    (i : Nat) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t a d l old i⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
