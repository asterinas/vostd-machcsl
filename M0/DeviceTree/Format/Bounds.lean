import M0.DeviceTree.Format.Lexical

/-! Local inversion facts for the reader. The number of structure words
already bounds every possible successful run, including the final END. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

/-- Expose the successful reads for proofs about other consumers of
the same bytes. -/
inductive Decoded (dt : File) (h : Header) (j : Nat) : Head → Prop where
  | enter {name : Name} (tag : word dt j = 1)
      (raw : cstr dt (j+4) (h.stop-(j+4)) = some name)
      (pad : align4 (j+5+name.length) ≤ h.stop) :
      Decoded dt h j (.more (.enter name) (align4 (j+5+name.length)))
  | leave (tag : word dt j = 2) : Decoded dt h j (.more .leave (j+4))
  | property {key : Name} (tag : word dt j = 3) (room : j+12 ≤ h.stop)
      (fits : (decide (j+12+word dt (j+4) ≤ h.stop) &&
        decide (h.strings + word dt (j+8) < h.stringsEnd)) = true)
      (raw : cstr dt (h.strings + word dt (j+8))
        (h.stringsEnd-(h.strings + word dt (j+8))) = some key)
      (pad : align4 (j+12+word dt (j+4)) ≤ h.stop) :
      Decoded dt h j (.more (.property key ⟨j+12,word dt (j+4)⟩) (align4 (j+12+word dt (j+4))))
  | nop (tag : word dt j = 4) : Decoded dt h j (.more .nop (j+4))
  | last (tag : word dt j = 9) (bound : j+4 = h.stop) : Decoded dt h j .last

theorem read_spec {v : Head} (ok : read dt hdr j = some v) :
    j % 4 = 0 ∧ j+4 ≤ hdr.stop ∧ Decoded dt hdr j v := by
  unfold read at ok
  by_cases good : j % 4 = 0 ∧ j+4 ≤ hdr.stop
  · refine ⟨good.1,good.2,?_⟩
    simp only [guard,ite_eq_left good,pure,bind,Option.bind_some] at ok
    split at ok
    · rename_i tag
      obtain ⟨name,raw,rest⟩ := Option.bind_eq_some_iff.mp ok
      split at rest
      · rename_i pad
        cases rest
        exact .enter tag raw pad
      cases rest
    · rename_i tag
      cases ok
      exact .leave tag
    · rename_i tag
      split at ok
      · rename_i room
        simp only [Option.bind_some] at ok
        split at ok
        · rename_i fits
          simp only [Option.bind_some] at ok
          obtain ⟨key,raw,rest⟩ := Option.bind_eq_some_iff.mp ok
          split at rest
          · rename_i pad
            cases rest
            exact .property tag room fits raw pad
          cases rest
        cases ok
      cases ok
    · rename_i tag
      cases ok
      exact .nop tag
    · rename_i tag
      split at ok
      · rename_i bound
        cases ok
        exact .last tag bound
      cases ok
    cases ok
  simp [guard,good] at ok
  cases ok

theorem read_bound {sym : Symbol} (ok : read dt hdr j = some (.more sym k)) :
    j+4 ≤ k ∧ k ≤ hdr.stop ∧ k % 4 = 0 := by
  obtain ⟨al,room,dec⟩ := read_spec ok
  cases dec with
  | enter tag raw pad | property tag _ _ raw pad =>
    unfold align4 at pad ⊢
    omega
  | leave | nop => omega

theorem TokenStream.bound {ts : List Token} (s : TokenStream dt hdr j ts) :
    j + 4 * (ts.length+1) ≤ hdr.stop := by
  induction s with
  | last done =>
    have h := (read_spec done).2.1
    simpa using h
  | step first _ ih =>
    have step := read_bound first
    rw [List.length_cons]
    omega

theorem scan_iff {ts : List Token} :
    scan dt hdr j ((hdr.stop-j)/4) = some ts ↔ TokenStream dt hdr j ts := by
  refine ⟨scan_sound,fun s => s.scan_eq ?_⟩
  have := s.bound
  omega

end M0.Runtime.Fdt.Format
