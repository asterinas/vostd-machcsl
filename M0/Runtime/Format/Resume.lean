import M0.Runtime.Format.AfterRange
import M0.Runtime.Metadata.DescriptorCall
import M0.Runtime.Transport.Layout

/-! Recover the descriptor allocator inputs from the pre-formatting
report. The serial release changes a byte outside the stack and outside
all eight allocator fields. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped M0.FrameMeta
open Node (frame)
open Report (Word)
open Metadata.Descriptor (Resume resumeOfWords)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {b : BootConfig} {r q : RegMap} {xs ys : Bytes} {m t : Memory}

private theorem offStack {a : PAddr} {n : Nat} {x : BitVec (8*n)}
    (h : Word (Node.Cpus.memory xs m) a n x)
    (miss : (Span.mk initStackPA initStackSize (fun _ => 0)).covers a n ≠ true :=
      by decide +kernel) : Word (Node.Cpus.memory ys m) a n x :=
  (Allocation.cons_word (s := ⟨initStackPA,initStackSize,ys⟩) miss).mpr
    ((Allocation.cons_word (s := ⟨initStackPA,initStackSize,xs⟩) miss).mp h)

theorem beforeRelease (rep : Report b (frame r xs m))
    (same : ∀ j, 0x3d80 ≤ j → ys j = xs j) :
    Word (Node.Cpus.memory ys m) Rust.serialPA 4 0x102 ∧
    read ys 0x3de8 8 = resumePC := by
  have h : Word (Node.Cpus.memory ys m) (Report.metaPA-8) 8 resumePC :=
    keepStack rep.stack.2.2.2.1 same
  have hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (Report.metaPA-8) 8 = true := by
    decide +kernel
  have ra := (Allocation.head_word (s := ⟨initStackPA,initStackSize,ys⟩) hit).mp h
  have pos : (Report.metaPA-8).toNat - initStackPA.toNat = 0x3de8 := by decide +kernel
  simp only [Span.read,Span.offset,pos] at ra
  exact ⟨offStack rep.published.2.2.2.2.2.2.2.2,ra⟩

theorem afterRelease (rep : Report b (frame r xs m))
    (same : ∀ j, 0x3d80 ≤ j → ys j = xs j)
    (sep : View.separated (Node.Cpus.memory ys m)) (h : Unlock.Post b ys m q t) :
    Resume b (frame q ys t) := by
  refine resumeOfWords h.stack h.limit ?_ ⟨resumePC,?_⟩ ?_ ?_
  · exact h.writes.keep (keepStack rep.stack.2.2.1 same) (by decide +kernel)
  · exact h.writes.keep (keepStack rep.stack.2.2.2.1 same) (by decide +kernel)
  · obtain ⟨a,c,d,e,f,g,i,j⟩ := rep.allocator
    exact ⟨h.writes.keep (offStack a) (by decide +kernel),
      h.writes.keep (offStack c) (by decide +kernel),h.writes.keep (offStack d) (by decide +kernel),
      h.writes.keep (offStack e) (by decide +kernel),h.writes.keep (offStack f) (by decide +kernel),
      h.writes.keep (offStack g) (by decide +kernel),h.writes.keep (offStack i) (by decide +kernel),
      h.writes.keep (offStack j) (by decide +kernel)⟩
  · change View.separated (Node.Cpus.memory ys t)
    unfold View.separated
    rw [h.shape]
    exact sep

end M0.Runtime.Format.Console

namespace M0.Runtime.Input
open MachCSL M0.Early
open Node (frame)

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

theorem separatedOutput {img : Image} {n : Nat} {r : RegMap} {xs : Bytes} {m : Memory}
    (run : program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) n =
      some (KA.fmtWrite,frame r xs m)) (capacity : room i.config) (ys : Bytes) :
    View.separated (Node.Cpus.memory ys m) := by
  have sep := i.separatedStart k img capacity.dtb
  unfold View.separated at sep
  rw [← Allocation.runShape run] at sep
  exact sep

end M0.Runtime.Input
