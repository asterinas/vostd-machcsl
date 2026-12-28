import M0.Runtime.Format.Fields

/-! The range debug method selects lower hexadecimal display, saves its
frame and loads the actual tracked base for this RAM configuration. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 12000
set_option maxHeartbeats 6200000

def rangeSP := innerSP - 32
def hexSP := rangeSP - 32
def digitsPC := hexPC + 10
def rangeStack (st : Bytes) :=
  let s := write (fieldStack st) 0x3c98 8 (KA.fmtWrite+0x15a)
  write (write s 0x3c90 8 Metadata.argArray) 0x3c88 8 vtable

def hexRegs (r : RegMap) (v : PAddr) :=
  let s := (((rangeRegs r v).set 2 rangeSP).set 8 innerSP).set 11 0x62000020
  let s := ((s.set 12 (0x62000020#64 <<< 38)).set 9 metaSP).set 11 innerSP
  (s.set 1 (rangePC+0x2c+0x10000)).set 1 (rangePC+0x34)

def digitsStack (st : Bytes) := write (rangeStack st) 0x3c78 8 (rangePC+0x34)

def digitsRegs (b : BootConfig) (r : RegMap) (v : PAddr) :=
  (((((hexRegs r v).set 2 hexSP).set 16 innerSP).set 15 0).set 10 (trackedStart b))

variable {b : BootConfig} {st : Bytes} {rest : Memory} {img : Image}

private theorem readFlags : Report.Word (Node.Cpus.memory (rangeStack st) rest)
    (physical (innerSP+16)) 4 0x62000020 := by
  have hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical (innerSP+16)) 4 =
      true := by decide +kernel
  apply (Allocation.head_word (s := Span.mk _ _ (rangeStack st)) hit).mpr
  have pos : (physical (innerSP+16)).toNat - initStackPA.toNat = 0x3cb0 := by decide +kernel
  simp only [Span.read,Span.offset,pos]
  apply Allocation.read_word
  intro j hj
  unfold rangeStack fieldStack
  rw [write,ite_eq_right (by omega),write,ite_eq_right (by omega),write,ite_eq_right (by omega),
    write,ite_eq_right (by omega),write,ite_eq_right (by omega),write,ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem rangeRun (r : RegMap) (v : PAddr) (st : Bytes) (rest : Memory) :
    Early.run rangePC (frame (rangeRegs r v) (fieldStack st) rest) rangeEntry Allocation.imageBank =
      some (hexPC,frame (hexRegs r v) (rangeStack st) rest) := by
  dsimp only [rangeEntry,List.cons_append,List.nil_append]
  rw [Node.core (rangePC+2) 2 rangeSP,
    save rangeSP 1 24 (rangePC+4) 0x3c98,save rangeSP 8 16 (rangePC+6) 0x3c90,
    save rangeSP 9 8 (rangePC+8) 0x3c88,Node.core (rangePC+10) 8 innerSP]
  change Early.run (rangePC+10) (frame (((rangeRegs r v).set 2 rangeSP).set 8 innerSP)
    (rangeStack st) rest) _ _ = _
  rw [load .lw 11 11 16 (innerSP+16) (rangePC+12) readFlags]
  show Early.run _ _ _ _ = some _
  kernel_rfl

theorem digits_above (st : Bytes) (j : Nat) (hi : 0x3d80 ≤ j) :
    digitsStack st j = st j := by
  unfold digitsStack rangeStack
  rw [write,ite_eq_right (by omega),write,ite_eq_right (by omega),write,ite_eq_right (by omega),
    write,ite_eq_right (by omega),field_above _ _ hi]

private theorem hexLoad {t : RegMap} {lo : PAddr} (ha : t.get 10 = metaSP)
    (word : Report.Word (Node.Cpus.memory st rest) (physical metaSP) 8 lo) :
    Early.run (hexPC+8) (frame t st rest) (hexEntry.drop 4) Allocation.imageBank =
      some (digitsPC,frame (t.set 10 lo) st rest) := by
  dsimp only [hexEntry,List.drop]
  rw [load .ld 10 10 0 metaSP digitsPC word (by rw [effective,ha];exact BitVec.add_zero _)]
  rfl

theorem hexRun (r : RegMap) (w v : PAddr) (h : Report.Stack b (Node.Cpus.memory st rest)) :
    Early.run hexPC (frame (hexRegs (childRegs r w st) v) (rangeStack (childBytes r w st)) rest)
      hexEntry Allocation.imageBank =
    some (digitsPC,frame (digitsRegs b (childRegs r w st) v) (digitsStack (childBytes r w st)) rest) := by
  have hi : ∀ j, 0x3d80 ≤ j → digitsStack (childBytes r w st) j = st j :=
    fun j hj => (digits_above _ _ hj).trans (child_above _ _ _ _ hj)
  unfold hexEntry
  rw [Node.core (hexPC+2) 2 hexSP,save hexSP 1 24 (hexPC+4) 0x3c78,
      Node.core (hexPC+6) 16 innerSP,Node.core (hexPC+8) 15 0]
  change Early.run (hexPC+8) (frame (((((hexRegs (childRegs r w st) v).set 2 hexSP).set 16
    innerSP).set 15 0)) (digitsStack (childBytes r w st)) rest) _ _ = _
  have base : Report.Word (Node.Cpus.memory (digitsStack (childBytes r w st)) rest)
      (physical metaSP) 8 (trackedStart b) := keepStack h.1 hi
  exact hexLoad (t := ((((hexRegs (childRegs r w st) v).set 2 hexSP).set 16
    innerSP).set 15 0)) (by kernel_rfl) base

theorem toDigits (r : RegMap) (w v : PAddr) (data : FlagBytes img)
    (h : Report.Stack b (Node.Cpus.memory st rest))
    (ro : ReadOnly img (Node.Cpus.memory (childBytes r w st) rest)) :
    Early.run literalPC (frame (returned (childRegs r w st) v) (childBytes r w st) rest)
      rangePath Allocation.imageBank =
    some (digitsPC,frame (digitsRegs b (childRegs r w st) v) (digitsStack (childBytes r w st)) rest) := by
  have run := chain (longRun (childRegs r w st) v data ro) (chain (flagRun _ _ data ro)
    (chain (fieldRun r w v h) (chain (rangeRun _ _ _ _) (hexRun r w v h))))
  simpa only [rangePath,List.append_assoc] using run

end M0.Runtime.Format.Console
