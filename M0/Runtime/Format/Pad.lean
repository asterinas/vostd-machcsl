import M0.Runtime.Format.Level

/-! The formatter's width and precision flags are both clear. The fast
path saves the caller, skips padding and forwards the string to the
trait method after restoring all twelve saved registers. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

def padSP := localSP - 0x60
def padSaved : List (BitVec 5) := saved ++ [26]
def pushed (r : RegMap) (xs : Bytes) := pushAll r (formatter xs) padSaved 14
def fast (r : RegMap) :=
  (((r.set 2 padSP).set 18 0x60000020).set 13 0x18000000).set 13 0

variable {r : RegMap} {st : Bytes} {rest : Memory} {img : Image}

private theorem field {va : PAddr} {n : Nat} {v : BitVec (8*n)} (off : Nat)
    (word : read (formatter st) off n = v)
    (lo : 0x3d10 ≤ off := by decide +kernel)
    (hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical va) n = true :=
      by decide +kernel)
    (pos : (Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical va) = off :=
      by decide +kernel) :
    Report.Word (Node.Cpus.memory (pushed r st) rest) (physical va) n v := by
  apply (Allocation.head_word (s := Span.mk _ _ (pushed r st)) hit).mpr
  change read (pushed r st) ((Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical va)) n = v
  rw [pos]
  refine Eq.trans ?_ word
  apply Allocation.read_ext
  intro j _
  exact outside _ _ padSaved 14 (off+j) (by decide) (Or.inr (by omega))

private def normalized (r : RegMap) := (r.set 2 localSP).set 10 localSP

private theorem padRunSet (orig : RegMap) (st : Bytes) (rest : Memory) :
    Early.run padPC (frame (normalized orig) (formatter st) rest) padding Allocation.imageBank =
      some (padPC+0xda,frame (fast (normalized orig)) (pushed (normalized orig) st) rest) := by
  have flags : Report.Word (Node.Cpus.memory (pushed (normalized orig) st) rest) (physical (localSP+16)) 4 0x60000020 :=
    field 0x3d20 (by
      apply Allocation.read_word
      intro j hj
      rw [formatter,write,ite_eq_left (by omega),Nat.add_sub_cancel_left]
      have low : ∀ i : Fin 4, nthByte (n := 8) 0x60000020 i.val =
          nthByte (n := 4) 0x60000020 i.val := by decide +kernel
      exact low ⟨j,hj⟩)
  unfold padding
  rw [Node.core (padPC+2) 2 padSP,
      save padSP 1 0x58 (padPC+4) 0x3d08,
      save padSP 8 0x50 (padPC+6) 0x3d00,
      save padSP 9 0x48 (padPC+8) 0x3cf8,
      save padSP 18 0x40 (padPC+10) 0x3cf0,
      save padSP 19 0x38 (padPC+12) 0x3ce8,
      save padSP 20 0x30 (padPC+14) 0x3ce0,
      save padSP 21 0x28 (padPC+16) 0x3cd8,
      save padSP 22 0x20 (padPC+18) 0x3cd0,
      save padSP 23 0x18 (padPC+20) 0x3cc8,
      save padSP 24 0x10 (padPC+22) 0x3cc0,
      save padSP 25 0x8 (padPC+24) 0x3cb8,
      save padSP 26 0x0 (padPC+26) 0x3cb0]
  change Early.run (padPC+26) (frame ((normalized orig).set 2 padSP) (pushed (normalized orig) st) rest) _ _ = _
  rw [load .lwu 18 10 16 (localSP+16) (padPC+30) flags]
  kernel_rfl

def dispatch (r : RegMap) :=
  (((fast r).set 13 vtable).set 10 (KA.serialPort+2)).set 6 writerPC

def writerRegs (r : RegMap) :=
  (padSaved.foldl (fun s d => s.set d (r.get d)) (dispatch r)).set 2 localSP

private theorem savedAt (j : Nat) (off : PAddr)
    (hj : j < padSaved.length := by decide)
    (hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical (padSP+off)) 8 = true :=
      by decide +kernel)
    (pos : (Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical (padSP+off)) =
      slot (14+j) := by decide +kernel) :
    Report.Word (Node.Cpus.memory (pushed r st) rest) (physical (padSP+off)) 8
      (r.get padSaved[j]) := by
  apply (Allocation.head_word (s := Span.mk _ _ (pushed r st)) hit).mpr
  change read (pushed r st)
    ((Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical (padSP+off))) 8 = _
  rw [pos]
  exact restore _ _ padSaved 14 j (by decide) hj

private theorem emitRunSet {orig : RegMap} (data : Tables img) (ro : ReadOnly img (Node.Cpus.memory (pushed (normalized orig) st) rest)) :
    Early.run (padPC+0xda) (frame (fast (normalized orig)) (pushed (normalized orig) st) rest) emit Allocation.imageBank =
      some (writerPC,frame (writerRegs (normalized orig)) (pushed (normalized orig) st) rest) := by
  have table : Report.Word (Node.Cpus.memory (pushed (normalized orig) st) rest) (physical (localSP+8)) 8 vtable :=
    field 0x3d18 (by
      rw [formatter,Node.read_other _ _ _ _ (by decide),Node.read_write])
  have serial : Report.Word (Node.Cpus.memory (pushed (normalized orig) st) rest) (physical (localSP+0)) 8
      (KA.serialPort+2) :=
    field 0x3d10 (by
      rw [formatter,Node.read_other _ _ _ _ (by decide),Node.read_other _ _ _ _ (by decide),
        Node.read_write])
  unfold emit
  rw [load .ld 13 10 8 (localSP+8) (padPC+0xdc) table,
      load .ld 10 10 0 (localSP+0) (padPC+0xde) serial,
      load .ld 6 13 24 (vtable+24) (padPC+0xe2) (data.writer.word ro),
      load .ld 1 2 88 (padSP+88) (padPC+0xe4) (savedAt 0 88),
      load .ld 8 2 80 (padSP+80) (padPC+0xe6) (savedAt 1 80),
      load .ld 9 2 72 (padSP+72) (padPC+0xe8) (savedAt 2 72),
      load .ld 18 2 64 (padSP+64) (padPC+0xea) (savedAt 3 64),
      load .ld 19 2 56 (padSP+56) (padPC+0xec) (savedAt 4 56),
      load .ld 20 2 48 (padSP+48) (padPC+0xee) (savedAt 5 48),
      load .ld 21 2 40 (padSP+40) (padPC+0xf0) (savedAt 6 40),
      load .ld 22 2 32 (padSP+32) (padPC+0xf2) (savedAt 7 32),
      load .ld 23 2 24 (padSP+24) (padPC+0xf4) (savedAt 8 24),
      load .ld 24 2 16 (padSP+16) (padPC+0xf6) (savedAt 9 16),
      load .ld 25 2 8 (padSP+8) (padPC+0xf8) (savedAt 10 8),
      load .ld 26 2 0 (padSP+0) (padPC+0xfa) (savedAt 11 0)]
  rw [Node.core (padPC+0xfc) 2 localSP]
  show Early.run _ _ _ _ = some _
  kernel_rfl

theorem padRun (r : RegMap) (st : Bytes) (rest : Memory)
    (sp : r.get 2 = localSP) (fmt : r.get 10 = localSP) :
    Early.run padPC (frame r (formatter st) rest) padding Allocation.imageBank =
      some (padPC+0xda,frame (fast r) (pushed r st) rest) := by
  have step := padRunSet r st rest
  rwa [normalized,set_known _ _ _ sp,set_known _ _ _ fmt] at step

theorem emitRun (data : Tables img) (ro : ReadOnly img (Node.Cpus.memory (pushed r st) rest))
    (sp : r.get 2 = localSP) (fmt : r.get 10 = localSP) :
    Early.run (padPC+0xda) (frame (fast r) (pushed r st) rest) emit Allocation.imageBank =
      some (writerPC,frame (writerRegs r) (pushed r st) rest) := by
  have step := emitRunSet (orig := r) (st := st) (rest := rest) data
  rw [normalized,set_known _ _ _ sp,set_known _ _ _ fmt] at step
  exact step ro

end M0.Runtime.Format
