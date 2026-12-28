import M0.DeviceTree.Node.Descriptor
import M0.DeviceTree.Node.Stack
import M0.Runtime.Allocation.CountState

/-! Re-use the physical descriptor in the processor enumeration path,
where the caller's stack already contains live saved registers. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Node.Cpus
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Rust.PostFdt
open M0.Runtime.Allocation M0.Runtime.Report

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def memory (st : Bytes) (m : Memory) : Memory := ⟨initStackPA, initStackSize, st⟩ :: m

theorem protect {s t : Bytes} {m : Memory}
    (h : ∀ j, 0x3d20 ≤ j → t j = s j) {a : PAddr} {n : Nat} {v : BitVec (8*n)}
    (w : Word (memory s m) a n v) (ha : initStackPA.toNat + 0x3d20 ≤ a.toNat) :
    Word (memory t m) a n v := by
  let src : Span := ⟨initStackPA, initStackSize, s⟩
  let dst : Span := ⟨initStackPA, initStackSize, t⟩
  by_cases hit : src.covers a n = true
  · rw [memory, head_word (s := dst) hit]
    have eq := (head_word (s := src) hit).mp w
    refine Eq.trans ?_ eq
    apply read_ext
    intro j _
    apply h
    change 0x3d20 ≤ a.toNat - initStackPA.toNat + j
    omega
  rw [memory, cons_word (s := dst) hit]
  exact (cons_word (s := src) hit).mp w

theorem descriptor {s : Bytes} {m : Memory} {dt : File} {pa : PAddr}
    (h : Descriptor (memory s m) pa dt) (t : Bytes) :
    Descriptor (memory t m) pa dt := by
  apply h.keep
  intro a n v w ha
  have gap : initStackPA.toNat + initStackSize < globalPA.toNat := by decide +kernel
  have miss (u : Bytes) : (Span.mk initStackPA initStackSize u).covers a n ≠ true := by
    simp [Span.covers]
    omega
  exact (cons_word (miss t)).mpr ((cons_word (miss s)).mp w)

def context {b : BootConfig} (p : Plan b allowHigh) : Context where
  bank := b.ram
  blob := ⟨globalPA,0,fun _ => 0⟩
  rest := []
  contains := ⟨Nat.le_trans p.image.1 (by decide +kernel), Nat.le_trans (by decide +kernel) p.image.2⟩
  above := by decide +kernel

structure Fields (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File) : Prop where
  tree : Name.Record b.ram m pa dt
  start : Name.Located b.ram m (KA.deviceTree + 24) 4 (BitVec.ofNat 32 (Fdt.word dt 8))
  len : Name.Located b.ram m (KA.deviceTree + 52) 4 (BitVec.ofNat 32 (Fdt.word dt 36))

theorem fields {b : BootConfig} (p : Plan b allowHigh) {m : Memory} {dt : File} {pa : PAddr}
    (h : Descriptor m pa dt) : Fields b m pa dt := by
  exact ⟨⟨⟨p.legal _ _, h.base⟩, ⟨p.legal _ _, h.size⟩, ⟨p.legal _ _, h.strings⟩,
    ⟨p.legal _ _, h.bytes⟩⟩, ⟨p.legal _ _, h.start⟩, ⟨p.legal _ _, h.len⟩⟩

end M0.Runtime.Node.Cpus
