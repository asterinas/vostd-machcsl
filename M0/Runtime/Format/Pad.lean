import M0.Code.Advance
import M0.Runtime.Format.Level

/-! The formatter's width and precision flags are both clear. The fast
path saves the caller, skips padding and forwards the string to the
trait method after restoring all twelve saved registers. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

def padSP (d : LogFrame := .metadata) := localSP d - 0x60
def padSaved : List (BitVec 5) := saved ++ [26]
def pushed (r : RegMap) (xs : Bytes) (d : LogFrame := .metadata) := Spill.pushAll d.top r (formatter xs d) padSaved 14
def fast (r : RegMap) (d : LogFrame := .metadata) :=
  (((r.set 2 (padSP d)).set 18 0x60000020).set 13 0x18000000).set 13 0

variable {r : RegMap} {st : Bytes} {rest : Memory} {img : Image}

private theorem field (d : LogFrame) {va : PAddr} {n : Nat} {v : BitVec (8*n)} (off : Nat)
    (word : read (formatter st d) off n = v)
    (lo : (d.top - 0x70) ≤ off := by cases ‹LogFrame› <;> decide +kernel)
    (hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical va) n = true :=
      by cases ‹LogFrame› <;> decide +kernel)
    (pos : (Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical va) = off :=
      by cases ‹LogFrame› <;> decide +kernel) :
    Report.Word (Node.Cpus.memory (pushed r st d) rest) (physical va) n v := by
  apply (Allocation.head_word (s := Span.mk _ _ (pushed r st d)) hit).mpr
  change read (pushed r st d) ((Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical va)) n = v
  rw [pos]
  refine Eq.trans ?_ word
  apply Allocation.read_ext
  intro j _
  have enough : 0xd0 ≤ d.top := by cases d <;> decide +kernel
  exact Spill.outside (top := d.top) _ _ padSaved 14 (off+j) (by cases d <;> decide +kernel) (Or.inr (by omega))

private def normalized (r : RegMap) (d : LogFrame := .metadata) := (r.set 2 (localSP d)).set 10 (localSP d)

private theorem padRunSet (d : LogFrame) (orig : RegMap) (st : Bytes) (rest : Memory) :
    Early.run padPC (frame (normalized orig d) (formatter st d) rest) padding Allocation.imageBank =
      some ((rv_next% padPC [76]),frame (fast (normalized orig d) d) (pushed (normalized orig d) st d) rest) := by
  have flags : Report.Word (Node.Cpus.memory (pushed (normalized orig d) st d) rest) (physical ((localSP d)+16)) 4 0x60000020 :=
    field d (d.top - 0x60) (by
      have enough : 0x60 ≤ d.top := by cases d <;> decide +kernel
      apply Allocation.read_word
      intro j hj
      rw [formatter,write,ite_eq_left (by omega),Nat.add_sub_cancel_left]
      have low : ∀ i : Fin 4, nthByte (n := 8) 0x60000020 i.val =
          nthByte (n := 4) 0x60000020 i.val := by decide +kernel
      exact low ⟨j,hj⟩)
  unfold padding
  rw [Node.core (rv_next% padPC [1]) 2 (padSP d) (ok := by intro; cases d <;> kernel_rfl),
      save (padSP d) 1 0x58 (rv_next% padPC [2]) (d.top - 0x78),
      save (padSP d) 8 0x50 (rv_next% padPC [3]) (d.top - 0x80),
      save (padSP d) 9 0x48 (rv_next% padPC [4]) (d.top - 0x88),
      save (padSP d) 18 0x40 (rv_next% padPC [5]) (d.top - 0x90),
      save (padSP d) 19 0x38 (rv_next% padPC [6]) (d.top - 0x98),
      save (padSP d) 20 0x30 (rv_next% padPC [7]) (d.top - 0xa0),
      save (padSP d) 21 0x28 (rv_next% padPC [8]) (d.top - 0xa8),
      save (padSP d) 22 0x20 (rv_next% padPC [9]) (d.top - 0xb0),
      save (padSP d) 23 0x18 (rv_next% padPC [10]) (d.top - 0xb8),
      save (padSP d) 24 0x10 (rv_next% padPC [11]) (d.top - 0xc0),
      save (padSP d) 25 0x8 (rv_next% padPC [12]) (d.top - 0xc8),
      save (padSP d) 26 0x0 (rv_next% padPC [13]) (d.top - 0xd0)]
  change Early.run (rv_next% padPC [13]) (frame ((normalized orig d).set 2 (padSP d)) (pushed (normalized orig d) st d) rest) _ _ = _
  rw [load .lwu 18 10 16 ((localSP d)+16) (rv_next% padPC [14]) flags]
  cases d <;> kernel_rfl

def dispatch (r : RegMap) (d : LogFrame := .metadata) :=
  (((fast r d).set 13 vtable).set 10 (KA.serialPort+2)).set 6 writerPC

def writerRegs (r : RegMap) (d : LogFrame := .metadata) :=
  (padSaved.foldl (fun s d => s.set d (r.get d)) (dispatch r d)).set 2 (localSP d)

private theorem savedAt (d : LogFrame) (j : Nat) (off : PAddr)
    (hj : j < padSaved.length := by decide)
    (hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical ((padSP d)+off)) 8 = true :=
      by cases ‹LogFrame› <;> decide +kernel)
    (pos : (Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical ((padSP d)+off)) =
      Spill.slot d.top (14+j) := by cases ‹LogFrame› <;> decide +kernel) :
    Report.Word (Node.Cpus.memory (pushed r st d) rest) (physical ((padSP d)+off)) 8
      (r.get padSaved[j]) := by
  apply (Allocation.head_word (s := Span.mk _ _ (pushed r st d)) hit).mpr
  change read (pushed r st d)
    ((Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical ((padSP d)+off))) 8 = _
  rw [pos]
  exact Spill.restore (top := d.top) _ _ padSaved 14 j (by cases d <;> decide +kernel) hj

private theorem emitRunSet (d : LogFrame) {orig : RegMap} (data : Tables img) (ro : ReadOnly img (Node.Cpus.memory (pushed (normalized orig d) st d) rest)) :
    Early.run (rv_next% padPC [76]) (frame (fast (normalized orig d) d) (pushed (normalized orig d) st d) rest) emit Allocation.imageBank =
      some (writerPC,frame (writerRegs (normalized orig d) d) (pushed (normalized orig d) st d) rest) := by
  have table : Report.Word (Node.Cpus.memory (pushed (normalized orig d) st d) rest) (physical ((localSP d)+8)) 8 vtable :=
    field d (d.top - 0x68) (by
      rw [formatter,Node.read_other _ _ _ _ (by cases d <;> decide +kernel),Node.read_write])
  have serial : Report.Word (Node.Cpus.memory (pushed (normalized orig d) st d) rest) (physical ((localSP d)+0)) 8
      (KA.serialPort+2) :=
    field d (d.top - 0x70) (by
      rw [formatter,Node.read_other _ _ _ _ (by cases d <;> decide +kernel),Node.read_other _ _ _ _ (by cases d <;> decide +kernel),
        Node.read_write])
  unfold emit
  rw [load .ld 13 10 8 ((localSP d)+8) (rv_next% padPC [77]) table,
      load .ld 10 10 0 ((localSP d)+0) (rv_next% padPC [78]) serial,
      load .ld 6 13 24 (vtable+24) (rv_next% padPC [79]) (data.writer.word ro),
      load .ld 1 2 88 ((padSP d)+88) (rv_next% padPC [80]) (savedAt d 0 88),
      load .ld 8 2 80 ((padSP d)+80) (rv_next% padPC [81]) (savedAt d 1 80),
      load .ld 9 2 72 ((padSP d)+72) (rv_next% padPC [82]) (savedAt d 2 72),
      load .ld 18 2 64 ((padSP d)+64) (rv_next% padPC [83]) (savedAt d 3 64),
      load .ld 19 2 56 ((padSP d)+56) (rv_next% padPC [84]) (savedAt d 4 56),
      load .ld 20 2 48 ((padSP d)+48) (rv_next% padPC [85]) (savedAt d 5 48),
      load .ld 21 2 40 ((padSP d)+40) (rv_next% padPC [86]) (savedAt d 6 40),
      load .ld 22 2 32 ((padSP d)+32) (rv_next% padPC [87]) (savedAt d 7 32),
      load .ld 23 2 24 ((padSP d)+24) (rv_next% padPC [88]) (savedAt d 8 24),
      load .ld 24 2 16 ((padSP d)+16) (rv_next% padPC [89]) (savedAt d 9 16),
      load .ld 25 2 8 ((padSP d)+8) (rv_next% padPC [90]) (savedAt d 10 8),
      load .ld 26 2 0 ((padSP d)+0) (rv_next% padPC [91]) (savedAt d 11 0)]
  rw [Node.core (rv_next% padPC [92]) 2 (localSP d) (ok := by intro; cases d <;> kernel_rfl)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

theorem padRun (d : LogFrame) (r : RegMap) (st : Bytes) (rest : Memory)
    (sp : r.get 2 = (localSP d)) (fmt : r.get 10 = (localSP d)) :
    Early.run padPC (frame r (formatter st d) rest) padding Allocation.imageBank =
      some ((rv_next% padPC [76]),frame (fast r d) (pushed r st d) rest) := by
  have step := padRunSet d r st rest
  rwa [normalized,set_known _ _ _ sp,set_known _ _ _ fmt] at step

theorem emitRun (d : LogFrame) (data : Tables img) (ro : ReadOnly img (Node.Cpus.memory (pushed r st d) rest))
    (sp : r.get 2 = (localSP d)) (fmt : r.get 10 = (localSP d)) :
    Early.run (rv_next% padPC [76]) (frame (fast r d) (pushed r st d) rest) emit Allocation.imageBank =
      some (writerPC,frame (writerRegs r d) (pushed r st d) rest) := by
  have step := emitRunSet d (orig := r) (st := st) (rest := rest) data
  rw [normalized,set_known _ _ _ sp,set_known _ _ _ fmt] at step
  exact step ro

end M0.Runtime.Format
