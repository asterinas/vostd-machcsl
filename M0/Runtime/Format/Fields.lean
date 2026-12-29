import M0.Code.Advance
import M0.Runtime.Format.Flags

/-! Allocate the small Formatter on the active stack and dispatch the
range argument. All fields and both pointers are from the checked log. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 5600000

def rangeAddr : LogSite → PAddr
  | .metadata => metaSP
  | .allocator => KernelInit.linked.second + FrameAllocator.Take.frameShift + 0x170

structure RangeArg (d : LogSite) (m : Memory) : Prop where
  ptr : Report.Word m (physical d.array) 8 (rangeAddr d)
  format : Report.Word m (physical (d.array+8)) 8 rangePC

def rangeRegs (r : RegMap) (v : PAddr) (d : LogSite := .metadata) :=
  let s := (((flagRegs r v d).set 10 0).set 14 d.array).set 10 (rangeAddr d)
  ((s.set 14 rangePC).set 11 (innerSP d)).set 1 (rv_pc% KA.fmtWrite [124])

def fieldStack (st : Bytes) (d : LogSite := .metadata) :=
  let s := write (write st (d.top - 0xe0) 8 (KA.serialPort+2)) (d.top - 0xd8) 8 vtable
  write (write (write s (d.top - 0xd0) 4 0x62000020) (d.top - 0xcc) 2 0) (d.top - 0xca) 2 0

variable {b : BootConfig} {st : Bytes} {rest : Memory} {r : RegMap}

private theorem fieldStore {i : Site} {ops : List Site} {pc : PAddr} (op : Store) (sp : PAddr) (rt : BitVec 5)
    (k : BitVec 12) (npc : PAddr) (off : Nat)
    (he : effective r 2 k = sp + BitVec.signExtend 64 k := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .store op 2 rt k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl)
    (hl : legal (sp + BitVec.signExtend 64 k) op.width Allocation.imageBank = true := by cases ‹LogSite› <;> decide +kernel)
    (hc : (Span.mk initStackPA initStackSize (fun _ => 0)).covers
      (physical (sp + BitVec.signExtend 64 k)) op.width = true := by cases ‹LogSite› <;> decide +kernel)
    (ho : (Span.mk initStackPA initStackSize (fun _ => 0)).offset
      (physical (sp + BitVec.signExtend 64 k)) = off := by cases ‹LogSite› <;> decide +kernel) :
    Early.run pc (frame r st rest) (i :: ops) Allocation.imageBank =
      Early.run npc (frame r (write st off op.width (op.value (r.get rt))) rest) ops
        Allocation.imageBank := by
  change (Span.mk initStackPA initStackSize st).covers _ op.width = true at hc
  change (Span.mk initStackPA initStackSize st).offset _ = off at ho
  unfold effective at he
  rw [Early.run,ite_eq_left hp,ha,hn]
  simp only [frame,Act.run,Store.run,withWord_eq,applyWord_eq,he,hl,
    ite_true,access,hc,Span.set,ho,Option.map_some,Option.bind_some]

theorem child_above (d : LogSite) (r : RegMap) (w : PAddr) (st : Bytes) (j : Nat) (hi : d.top ≤ j) :
    childBytes r w st d j = st j := by
  unfold childBytes innerSaved Layer.spill childStack
  have ample : 0xe0 ≤ d.frame.top := by cases d <;> decide +kernel
  change d.frame.top ≤ j at hi
  rw [Spill.outside _ _ _ _ _ (by cases d <;> decide +kernel) (Or.inr (by omega)),above d _ _ hi,stored_above d _ _ _ _ hi]

theorem fieldRun (d : LogSite) (r : RegMap) (w v : PAddr)
    (h : RangeArg d (Node.Cpus.memory st rest)) :
    Early.run fieldsPC (frame (flagRegs (childRegs r w st d) v d) (childBytes r w st d) rest)
      fields Allocation.imageBank =
      some (rangePC,frame (rangeRegs (childRegs r w st d) v d) (fieldStack (childBytes r w st d) d) rest) := by
  obtain ⟨ptr,fn⟩ := h
  unfold fields
  rw [Node.core (rv_next% fieldsPC [1]) 10 0,Node.core (rv_next% fieldsPC [2]) 14 d.array (ok := by intro; cases d <;> kernel_rfl),
      load .ld 10 14 0 d.array (rv_next% fieldsPC [3]) (keepStackAt d ptr (child_above d r w st)),
      load .ld 14 14 8 (d.array+8) (rv_next% fieldsPC [4]) (keepStackAt d fn (child_above d r w st)),
      save (innerSP d) 18 0 (rv_next% fieldsPC [5]) (d.top - 0xe0),
      save (innerSP d) 9 8 (rv_next% fieldsPC [6]) (d.top - 0xd8),
      fieldStore .sw (innerSP d) 11 16 (rv_next% fieldsPC [7]) (d.top - 0xd0),
      fieldStore .sh (innerSP d) 12 20 (rv_next% fieldsPC [8]) (d.top - 0xcc),
      fieldStore .sh (innerSP d) 13 22 (rv_next% fieldsPC [9]) (d.top - 0xca)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

theorem field_above (d : LogSite) (st : Bytes) (j : Nat) (hi : (d.top - 0xc8) ≤ j) : fieldStack st d j = st j := by
  have ample : 0xe0 ≤ d.top := by cases d <;> decide +kernel
  unfold fieldStack
  repeat' rw [write,ite_eq_right (by omega)]

end M0.Runtime.Format.Console
