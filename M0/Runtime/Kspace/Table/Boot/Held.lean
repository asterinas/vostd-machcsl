import M0.Runtime.Kspace.Table.Boot.Inspect
import M0.Runtime.Kspace.Table.DirectMap.Held
import M0.Runtime.Kspace.Table.Boot.Foreground

/-! The active cursor guard remains locked even after DFS, returning
the cursor, its relocation and dispatch to the first mapping operation.
This is a claim about the descriptor bytes in the verified state. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2100000

variable {img : Image} {b : BootConfig} {m : Memory} {a limit : PAddr}
    {s t u v : State} {x : BitVec 32} {r : FreeRAM}

open private M0.Runtime.Kspace.Table.Boot.lockByte from M0.Runtime.Kspace.Table.Boot.Foreground

theorem Cursor.Lock.Held.byte [Board] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (h : Cursor.Lock.Held b m a limit) :
    owns (GF := GF) m ⊢ ⌜Word m (Cursor.Lock.field b a) 1 1⌝ := by
  obtain ⟨z,clear,word⟩ := h.locked
  iintro Hm
  ihave %lock := Segment.subword (GF := GF) (i := 0) (p := Cursor.Lock.field b a) word rfl
    (by decide) $$ Hm
  ipureintro
  rw [M0.Runtime.Kspace.Table.Boot.lockByte clear] at lock
  exact lock

namespace Boot

theorem Directed.held (h : Directed img b t r a x) (p : Plan b) (cov : Descriptor.covered b) :
    Cursor.Lock.Held b t.mem (scanTable a b.limit) b.limit := by
  obtain ⟨_,done,_,_,⟨_,_,start,entered,walk⟩,cell,acquired⟩ := h
  have ready := done.approach p cov
  exact acquired.held p
    (Cursor.Lock.fromCaller p ready.toReady start entered walk cell ready.depth)

theorem Scanned.held (h : Scanned img b v r a x) (p : Plan b) (cov : Descriptor.covered b) :
    Cursor.Lock.Held b v.mem (scanTable a b.limit) b.limit := by
  obtain ⟨t,u,directed,start,_,trace⟩ := h
  have room := (directed.ready p cov).1.room
  have := room.upper
  have locked := (directed.held p cov).keep p start.writes (by rw [room.beginAt]; omega)
  split at trace
  · rename_i wide
    rw [scanTable,Cursor.Find.chosen,ite_eq_left wide] at locked ⊢
    exact locked.root p room (by decide +kernel) trace.trace
  rw [trace.mem]
  exact locked

theorem Prepared.held (h : Prepared img b v r a x) (p : Plan b) (cov : Descriptor.covered b) :
    Cursor.Lock.Held b v.mem (scanTable a b.limit) b.limit := by
  obtain ⟨_,_,scan,finished,_⟩ := h
  exact (scan.held p cov).finish p ⟨cursorRoom,by decide +kernel⟩ finished

theorem AtMap.held (h : AtMap img b v r a x) (p : Plan b) (cov : Descriptor.covered b) :
    Cursor.Lock.Held b v.mem (scanTable a b.limit) b.limit := by
  obtain ⟨_,prepared,call⟩ := h
  exact (prepared.held p cov).atMap p cursorRoom call

theorem Inspected.held (h : Inspected img b v r a x) (p : Plan b) (cov : Descriptor.covered b) :
    Cursor.Lock.Held b v.mem (scanTable a b.limit) b.limit := by
  obtain ⟨_,atMap,inspect⟩ := h
  exact (atMap.held p cov).inspected p (atMap.ready p cov).call inspect

end Boot
end M0.Runtime.Kspace.Table
