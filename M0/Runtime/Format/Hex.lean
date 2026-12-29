import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.Format.Fields

/-! The range debug method selects lower hexadecimal display, saves its
frame and loads the actual tracked base for this RAM configuration. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 6200000

def rangeSP (d : LogSite := .metadata) := (innerSP d) - 32
def hexSP (d : LogSite := .metadata) := (rangeSP d) - 32
def digitsPC := rv_next% hexPC [5]
def rangeStack (st : Bytes) (d : LogSite := .metadata) :=
  let s := write (fieldStack st d) (d.top - 0xe8) 8 (rv_pc% KA.fmtWrite [124])
  write (write s (d.top - 0xf0) 8 d.array) (d.top - 0xf8) 8 vtable

def hexRegs (r : RegMap) (v : PAddr) (d : LogSite := .metadata) :=
  let s := (((rangeRegs r v d).set 2 (rangeSP d)).set 8 (innerSP d)).set 11 0x62000020
  let s := ((s.set 12 (0x62000020#64 <<< 38)).set 9 (rangeAddr d)).set 11 (innerSP d)
  (s.set 1 (PcRel.upper (rv_next% rangePC [17]) hexPC)).set 1 (rv_next% rangePC [19])

def digitsStack (st : Bytes) (d : LogSite := .metadata) := write (rangeStack st d) (d.top - 0x108) 8 (rv_next% rangePC [19])

def startDigits (d : LogSite) (lo : PAddr) (r : RegMap) (v : PAddr) :=
  (((((hexRegs r v d).set 2 (hexSP d)).set 16 (innerSP d)).set 15 0).set 10 (lo))

variable {b : BootConfig} {st : Bytes} {rest : Memory} {img : Image}

/-- The formatter remains live while both range endpoints are emitted. -/
structure LiveFields (xs : Bytes) (d : LogSite := .metadata) : Prop where
  receiver : read xs (d.top - 0xe0) 8 = KA.serialPort+2
  table : read xs (d.top - 0xd8) 8 = vtable
  flags : read xs (d.top - 0xd0) 4 = 0x62000020
  width : read xs (d.top - 0xcc) 2 = 0

theorem LiveFields.keep {xs : Bytes} {d : LogSite} (h : LiveFields st d)
    (eq : ∀ j, (d.top - 0xe0) ≤ j → xs j = st j) : LiveFields xs d := by
  have same (i n : Nat) (hi : (d.top - 0xe0) ≤ i) : read xs i n = read st i n :=
    Allocation.read_ext _ _ _ _ (fun _ _ => eq _ (by omega))
  exact ⟨(same _ _ (by cases d <;> decide +kernel)).trans h.receiver,(same _ _ (by cases d <;> decide +kernel)).trans h.table,
    (same _ _ (by cases d <;> decide +kernel)).trans h.flags,(same _ _ (by cases d <;> decide +kernel)).trans h.width⟩

theorem rangeFields (d : LogSite) (st : Bytes) : LiveFields (rangeStack st d) d := by
  have ample : 0x100 ≤ d.top := by cases d <;> decide +kernel
  have hs : LiveFields (fieldStack st d) d := by
    constructor <;> apply Allocation.read_word <;> intro j hj <;> unfold fieldStack <;>
      repeat' first
        | (rw [write,ite_eq_left (by omega),Nat.add_sub_cancel_left]; done)
        | rw [write,ite_eq_right (by omega)]
  apply hs.keep
  intro j hj
  unfold rangeStack
  repeat' rw [write,ite_eq_right (by omega)]

theorem stackWord {n : Nat} {x : BitVec (8*n)} {off : Nat} (a : PAddr)
    (word : read st off n = x)
    (hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical a) n = true :=
      by first | decide +kernel | cases ‹LogSite› <;> decide +kernel)
    (pos : (physical a).toNat - initStackPA.toNat = off := by first | decide +kernel | cases ‹LogSite› <;> decide +kernel) :
    Report.Word (Node.Cpus.memory st rest) (physical a) n x := by
  apply (Allocation.head_word (s := Span.mk _ _ st) hit).mpr
  simp only [Span.read,Span.offset,pos,word]

theorem rangeRun (d : LogSite) (r : RegMap) (v : PAddr) (st : Bytes) (rest : Memory) :
    Early.run rangePC (frame (rangeRegs r v d) (fieldStack st d) rest) rangeEntry Allocation.imageBank =
      some (hexPC,frame (hexRegs r v d) (rangeStack st d) rest) := by
  dsimp only [rangeEntry,List.cons_append,List.nil_append]
  rw [Node.core (rv_next% rangePC [1]) 2 (rangeSP d) (ok := by intro; cases d <;> kernel_rfl),
    save (rangeSP d) 1 24 (rv_next% rangePC [2]) (d.top - 0xe8),save (rangeSP d) 8 16 (rv_next% rangePC [3]) (d.top - 0xf0),
    save (rangeSP d) 9 8 (rv_next% rangePC [4]) (d.top - 0xf8),Node.core (rv_next% rangePC [5]) 8 (innerSP d) (ok := by intro; cases d <;> kernel_rfl)]
  change Early.run (rv_next% rangePC [5]) (frame (((rangeRegs r v d).set 2 (rangeSP d)).set 8 (innerSP d))
    (rangeStack st d) rest) _ _ = _
  rw [load .lw 11 11 16 ((innerSP d)+16) (rv_next% rangePC [6])
      (stackWord _ (rangeFields d st).flags)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

theorem rangeAbove (d : LogSite) (st : Bytes) (j : Nat) (hi : (d.top - 0xc8) ≤ j) : rangeStack st d j = st j := by
  have ample : 0x100 ≤ d.top := by cases d <;> decide +kernel
  unfold rangeStack
  rw [write,ite_eq_right (by omega),write,ite_eq_right (by omega),
    write,ite_eq_right (by omega),field_above d _ _ hi]

theorem digits_above (d : LogSite) (st : Bytes) (j : Nat) (hi : (d.top - 0xc8) ≤ j) :
    digitsStack st d j = st j := by
  have ample : 0x110 ≤ d.top := by cases d <;> decide +kernel
  rw [digitsStack,write,ite_eq_right (by omega),rangeAbove d _ _ hi]

private theorem hexLoad (d : LogSite) {t : RegMap} {lo : PAddr} (ha : t.get 10 = (rangeAddr d))
    (word : Report.Word (Node.Cpus.memory st rest) (physical (rangeAddr d)) 8 lo) :
    Early.run (rv_next% hexPC [4]) (frame t st rest) (hexEntry.drop 4) Allocation.imageBank =
      some (digitsPC,frame (t.set 10 lo) st rest) := by
  dsimp only [hexEntry,List.drop]
  rw [load .ld 10 10 0 (rangeAddr d) digitsPC word (by rw [effective,ha];exact BitVec.add_zero _)]
  rfl

theorem hexRun (d : LogSite) {lo : PAddr} (r : RegMap) (w v : PAddr) (h : Report.Word (Node.Cpus.memory st rest) (physical (rangeAddr d)) 8 lo) :
    Early.run hexPC (frame (hexRegs (childRegs r w st d) v d) (rangeStack (childBytes r w st d) d) rest)
      hexEntry Allocation.imageBank =
    some (digitsPC,frame (startDigits d lo (childRegs r w st d) v) (digitsStack (childBytes r w st d) d) rest) := by
  have hi : ∀ j, d.top ≤ j → digitsStack (childBytes r w st d) d j = st j :=
    fun j hj => (digits_above d _ _ (by omega)).trans (child_above d _ _ _ _ hj)
  unfold hexEntry
  rw [Node.core (rv_next% hexPC [1]) 2 (hexSP d) (ok := by intro; cases d <;> kernel_rfl),save (hexSP d) 1 24 (rv_next% hexPC [2]) (d.top - 0x108),
      Node.core (rv_next% hexPC [3]) 16 (innerSP d) (ok := by intro; cases d <;> kernel_rfl),Node.core (rv_next% hexPC [4]) 15 0]
  change Early.run (rv_next% hexPC [4]) (frame (((((hexRegs (childRegs r w st d) v d).set 2 (hexSP d)).set 16
    (innerSP d)).set 15 0)) (digitsStack (childBytes r w st d) d) rest) _ _ = _
  have base : Report.Word (Node.Cpus.memory (digitsStack (childBytes r w st d) d) rest)
      (physical (rangeAddr d)) 8 (lo) := keepStackAt d h hi
  exact hexLoad d (t := ((((hexRegs (childRegs r w st d) v d).set 2 (hexSP d)).set 16
    (innerSP d)).set 15 0)) (by kernel_rfl) base

theorem toDigitsAt {d : LogSite} {lo : PAddr} (r : RegMap) (w v : PAddr) (data : FlagBytes img d)
    (arg : RangeArg d (Node.Cpus.memory st rest))
    (h : Report.Word (Node.Cpus.memory st rest) (physical (rangeAddr d)) 8 lo)
    (ro : ReadOnly img (Node.Cpus.memory (childBytes r w st d) rest)) :
    Early.run literalPC (frame (returned (childRegs r w st d) v d) (childBytes r w st d) rest)
      rangePath Allocation.imageBank =
    some (digitsPC,frame (startDigits d lo (childRegs r w st d) v) (digitsStack (childBytes r w st d) d) rest) := by
  have run := chain (longRun (childRegs r w st d) v data ro) (chain (flagRun (childRegs r w st d) v data ro)
    (chain (fieldRun d r w v arg) (chain (rangeRun d (childRegs r w st d) v (childBytes r w st d) rest) (hexRun d r w v h))))
  simpa only [rangePath,List.append_assoc] using run

def digitsRegs (b : BootConfig) (r : RegMap) (v : PAddr) :=
  startDigits .metadata (trackedStart b) r v

theorem toDigits (r : RegMap) (w v : PAddr) (data : FlagBytes img)
    (h : Report.Stack b (Node.Cpus.memory st rest))
    (ro : ReadOnly img (Node.Cpus.memory (childBytes r w st) rest)) :
    Early.run literalPC (frame (returned (childRegs r w st) v) (childBytes r w st) rest)
      rangePath Allocation.imageBank =
    some (digitsPC,frame (digitsRegs b (childRegs r w st) v) (digitsStack (childBytes r w st)) rest) := by
  obtain ⟨base,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ptr,fn⟩ := h
  exact toDigitsAt (d := .metadata) (w := w) (st := st) (rest := rest) r (v := v) data ⟨ptr,fn⟩ base ro

end M0.Runtime.Format.Console
