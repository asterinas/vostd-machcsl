import M0.DeviceTree.Arguments.ArgMemory

/-! Reuse the file, global and read-only proofs at every possible value
of the two writable spans. Loads from the expanded stack and stores into
it follow from the same split at the 16 KiB boundary. -/
namespace M0.Runtime.Reloc.Args
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {allowHigh : Bool}
    (i : Input machine dt pa fw) {img : Image} {e : Env}

theorem backing (h : Geometry.Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (pos : e.base = Rust.linearVA pa) :
    @Backing Stack.Window.whole e (data img dt) i.config.ram (memory i img) := by
  have small (lo : Bytes) := access (files i ok mapped (published i img lo)) (i.plan h)
    pos ((published i img lo).globals i ok (fun _ => 0)) (onceByte i img h lo)
  have above : initStackPA.toNat < pa.toNat := by
    exact Nat.lt_trans (by decide +kernel : initStackPA.toNat < Stack.localBank.limit)
      (files i ok mapped (published i img (fun _ => 0))).above
  have after : ∀ s ∈ mid i img, initStackPA.toNat ≤ s.base.toNat := by
    intro s hs
    change s ∈ [Node.blob pa dt,⟨initRoPA,initRoSize,roBytes img⟩,
      ⟨globalPA,56,Input.Tail.fromWords (Input.record pa dt)⟩] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact Nat.le_of_lt above
    · exact (by decide +kernel : initStackPA.toNat ≤ initRoPA.toNat)
    exact (by decide +kernel : initStackPA.toNat ≤ globalPA.toNat)
  refine @Backing.mk Stack.Window.whole _ _ _ _ (@Reads.mk Stack.Window.whole _ _ _ _ ?_ ?_ ?_ ?_) ?_
  · intro st
    exact (small (Split.lower (below img) st)).extra (Split.upper st)
  · refine ⟨?_,(small (fun _ => 0)).inside.2⟩
    simp only [Input.tailOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact Nat.le_trans (Nat.le_add_right _ _) ok.1.2
  · intro st
    exact (small (Split.lower (below img) st)).text (Split.upper st)
  · intro st a n _ hit
    have miss : ¬ @inStack Stack.Window.initial a n = true := by
      have gap : initStackPA.toNat + initStackSize < initRoPA.toNat := by decide +kernel
      change (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical a) n ≠ true
      simp only [ne_eq,inRO,Span.covers,Bool.and_eq_true,decide_eq_true_eq] at hit ⊢
      omega
    exact (small (Split.lower (below img) st)).ro (Split.upper st) a n miss hit
  intro st a n v
  exact Split.transfer (mid i img) ((body i img).drop 5) (below img) st a n v after

end M0.Runtime.Reloc.Args
