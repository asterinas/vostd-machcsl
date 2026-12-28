import M0.Runtime.Format.Flags

/-! Allocate the small Formatter on the active stack and dispatch the
range argument. All fields and both pointers are from the checked log. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)
open Metadata (argArray)

set_option maxRecDepth 65536
set_option maxHeartbeats 5600000

def rangeRegs (r : RegMap) (v : PAddr) :=
  let s := (((flagRegs r v).set 10 0).set 14 argArray).set 10 metaSP
  ((s.set 14 rangePC).set 11 innerSP).set 1 (KA.fmtWrite+0x15a)

def fieldStack (st : Bytes) :=
  let s := write (write st 0x3ca0 8 (KA.serialPort+2)) 0x3ca8 8 vtable
  write (write (write s 0x3cb0 4 0x62000020) 0x3cb4 2 0) 0x3cb6 2 0

variable {b : BootConfig} {st : Bytes} {rest : Memory} {r : RegMap}

private theorem fieldStore {i : Site} {ops : List Site} {pc : PAddr} (op : Store) (sp : PAddr) (rt : BitVec 5)
    (k : BitVec 12) (npc : PAddr) (off : Nat)
    (he : effective r 2 k = sp + BitVec.signExtend 64 k := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .store op 2 rt k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl)
    (hl : legal (sp + BitVec.signExtend 64 k) op.width Allocation.imageBank = true := by decide +kernel)
    (hc : (Span.mk initStackPA initStackSize (fun _ => 0)).covers
      (physical (sp + BitVec.signExtend 64 k)) op.width = true := by decide +kernel)
    (ho : (Span.mk initStackPA initStackSize (fun _ => 0)).offset
      (physical (sp + BitVec.signExtend 64 k)) = off := by decide +kernel) :
    Early.run pc (frame r st rest) (i :: ops) Allocation.imageBank =
      Early.run npc (frame r (write st off op.width (op.value (r.get rt))) rest) ops
        Allocation.imageBank := by
  change (Span.mk initStackPA initStackSize st).covers _ op.width = true at hc
  change (Span.mk initStackPA initStackSize st).offset _ = off at ho
  unfold effective at he
  rw [Early.run,ite_eq_left hp,ha,hn]
  simp only [frame,Act.run,Store.run,withWord_eq,applyWord_eq,he,hl,
    ite_true,access,hc,Span.set,ho,Option.map_some,Option.bind_some]

theorem child_above (r : RegMap) (w : PAddr) (st : Bytes) (j : Nat) (hi : 0x3d80 ≤ j) :
    childBytes r w st j = st j := by
  unfold childBytes innerSaved childStack
  rw [outside _ _ _ _ _ (by decide) (Or.inr (by omega)),above _ _ hi,stored_above _ _ _ _ hi]

theorem fieldRun (r : RegMap) (w v : PAddr)
    (h : Report.Stack b (Node.Cpus.memory st rest)) :
    Early.run fieldsPC (frame (flagRegs (childRegs r w st) v) (childBytes r w st) rest)
      fields Allocation.imageBank =
      some (rangePC,frame (rangeRegs (childRegs r w st) v) (fieldStack (childBytes r w st)) rest) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ptr,fn⟩ := h
  unfold fields
  rw [Node.core (fieldsPC+4) 10 0,Node.core (fieldsPC+8) 14 argArray,
      load .ld 10 14 0 argArray (fieldsPC+10) (keepStack ptr (child_above r w st)),
      load .ld 14 14 8 (metaSP+0x40) (fieldsPC+12) (keepStack fn (child_above r w st)),
      save innerSP 18 0 (fieldsPC+14) 0x3ca0,
      save innerSP 9 8 (fieldsPC+16) 0x3ca8,
      fieldStore .sw innerSP 11 16 (fieldsPC+18) 0x3cb0,
      fieldStore .sh innerSP 12 20 (fieldsPC+22) 0x3cb4,
      fieldStore .sh innerSP 13 22 (fieldsPC+26) 0x3cb6]
  show Early.run _ _ _ _ = some _
  kernel_rfl

theorem field_above (st : Bytes) (j : Nat) (hi : 0x3d80 ≤ j) : fieldStack st j = st j := by
  unfold fieldStack
  repeat' rw [write,ite_eq_right (by omega)]

end M0.Runtime.Format.Console
