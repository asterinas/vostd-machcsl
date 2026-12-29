import M0.Runtime.Reloc.Globals
import M0.DeviceTree.Arguments.ArgMemory

/-! Separate the untouched BSS and data words from the read-only view
used by the parser. Only the selected linked data fields have prescribed ELF
values. Everything else follows from BSS clearing or earlier stores. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open View Geometry Allocation M0.Rust.PostFdt

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Globals
open Input.Tail

def data (img : Image) : Span := ⟨dataPA,dataSize,fromImage img dataPA⟩
def counters (img : Image) : Span := ⟨countersPA,countersSize,fromImage img countersPA⟩
def ro (img : Image) : Span := ⟨initRoPA,initRoSize,roBytes img⟩

def imageOK (img : Image) : Bool :=
  (ro img).read Log.lookup 1 == 5 &&
  (data img).read (wordAt sourcePA apHartWord) 8 == 0xffffffff00000000 &&
  (data img).read (wordAt sourcePA flushWord) 8 == 8 &&
  (data img).read current 4 == 0 &&
  (counters img).read (KA.highPA KA.listId) 8 == 1 &&
  (data img).read (KA.highPA KA.bootDismissed) 1 == 0

structure Saved (m : Memory) : Prop where
  lock : Report.Word m Report.alloc 4 0
  level : Report.Word m Logger.logPA 1 0
  isa : Report.Word m (KA.highPA KA.isaExtensions + 16) 4 0
  serial : Report.Word m Rust.serialPA 4 2
  custom : Report.Word m (Logger.logPA+24) 1 0
  state : Report.Word m Logger.statePA 8 0
  max : ∃ v, Report.Word m Logger.maxPA 8 v
  ptr : Report.Word m Report.storages 8 0
  length : Report.Word m (Report.storages+8) 8 0
  empty : Report.Word m flag 4 0
  offset : Report.Word m (wordAt sourcePA apHartWord) 8 0xffffffff00000000
  mode : Report.Word m (wordAt sourcePA flushWord) 8 8
  id : Report.Word m current 4 0
  cmd : Report.Word m (KA.highPA KA.cmdOnce) 4 0

private theorem imageWord {m : Memory} {img : Image} {a : PAddr} {n : Nat} {x : BitVec (8*n)}
    (sep : View.separated m) (sp : hasSpan m (data img)) (v : (data img).read a n = x)
    (hit : (Span.mk dataPA dataSize (fun _ => 0)).covers a n = true := by decide +kernel) :
    Report.Word m a n x := (View.field sep sp hit).mpr v

private theorem seed {m : Memory} {img : Image} (sep : View.separated m)
    (lo : hasSpan m ⟨Bss.startPA,beforeOnce,fun _ => 0⟩)
    (mid : hasSpan m ⟨oncePA+8,afterOnce,fun _ => 0⟩)
    (hi : hasSpan m ⟨earlyPA+4,Input.Tail.afterEarly,fun _ => 0⟩)
    (serial : hasSpan m ⟨Rust.serialPA,4,nthByte (n := 4) 2⟩)
    (elf : hasSpan m (data img)) (ok : imageOK img = true) : Saved m := by
  simp only [imageOK,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨_,offset⟩,mode⟩,id⟩,_⟩,_⟩ := ok
  refine ⟨?_,?_,?_,?_,?_,?_,⟨0,?_⟩,?_,?_,?_,imageWord sep elf offset,
    imageWord sep elf mode,imageWord sep elf id,?_⟩
  all_goals
    first
    | rw [View.field sep mid (by decide +kernel)]
    | rw [View.field sep lo (by decide +kernel)]
    | rw [View.field sep hi (by decide +kernel)]
    | rw [View.field sep serial (by decide +kernel)]
    decide +kernel

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw)

theorem atArgs (h : Suitable i.config allowHigh) (image : imageOK img = true) (st : Bytes) :
    Saved (Args.memory i img st) :=
  seed (Args.sep i img h st)
    (Args.span i img _ (List.mem_of_getElem? (i := 9) rfl))
    (Args.span i img _ (List.mem_of_getElem? (i := 6) rfl))
    (Args.span i img _ (List.mem_of_getElem? (i := 8) rfl))
    (Args.span i img _ (List.mem_of_getElem? (i := 12) rfl))
    (Args.span i img _ (List.mem_of_getElem? (i := 10) rfl)) image

end Globals

end M0.Runtime.Reloc
