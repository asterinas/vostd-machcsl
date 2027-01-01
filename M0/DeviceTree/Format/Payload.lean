import M0.DeviceTree.Format.Cover
import M0.Certificates.Family.Payloads

/-! Check the provenance of the automatically proposed payload edits.
The choice of additional fields is irrelevant to this result. -/
namespace M0.Runtime.Fdt.Format
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries
open SkipTail (Word Tail)
open SkipReturn (Label Forest)
open SkipEnter.Properties (Items)
open Library (firstGap)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

variable {dt : File} {hdr : Header} {mask : Mask} {j k i n : Nat}
  {key : Name} {s : Scope} {ts xs suffix : List Token}

variable {doc : Document} {fill : Fill} {f : Field} {p : Hole} {t : Token}

open private M0.Runtime.Reloc.Family.Payloads.walk M0.Runtime.Reloc.Family.Payloads.Scope
  from M0.Certificates.Family.Payloads

private theorem payload_origin {anc : List M0.Runtime.Reloc.Family.Payloads.Scope} {holes : List Hole}
    (bytes : TokenStream dt hdr j ts) (mem : p ∈ M0.Runtime.Reloc.Family.Payloads.walk dt hdr j anc holes n) :
    p ∈ holes ∨ Payload ts p := by
  induction bytes generalizing n anc holes with
  | @last j done =>
    obtain ⟨_,room,dec⟩ := read_spec done
    cases dec with
    | last tag size =>
      cases n with
      | zero => cases mem
      | succ =>
        simp only [M0.Runtime.Reloc.Family.Payloads.walk,Id.run,pure,show ¬hdr.stop < j+4 by omega,ite_false,
          tag,List.mem_reverse] at mem
        exact .inl mem
  | @step j k sym ts first rest ih =>
    obtain ⟨_,room,dec⟩ := read_spec first
    cases n with
    | zero => cases mem
    | succ n =>
      have later {sym : Symbol} (h : Payload ts p) : Payload (⟨j,sym⟩::ts) p := by
        obtain ⟨f,src,h⟩ := h
        exact ⟨f,src.tail _,h⟩
      simp only [M0.Runtime.Reloc.Family.Payloads.walk,Id.run,pure,show ¬hdr.stop < j+4 by omega,ite_false] at mem
      cases dec with
      | enter tag raw _ =>
        simp only [tag,raw] at mem
        exact (ih mem).imp_right later
      | leave tag | nop tag =>
        simp only [tag] at mem
        exact (ih mem).imp_right later
      | @property key tag width fits raw pad =>
        obtain ⟨endOk,keyOk⟩ := Bool.and_eq_true_iff.mp fits
        have ok : ¬(hdr.stop < j+12+word dt (j+4) ∨ hdr.stringsEnd ≤ hdr.strings+word dt (j+8)) := by
          simp only [decide_eq_true_eq] at endOk keyOk
          omega
        cases anc with
        | nil => simp [tag] at mem
        | cons s anc =>
          simp only [tag,Bool.or_eq_true,decide_eq_true_eq,ok,ite_false] at mem
          rcases ih mem with included|old
          · split at included
            · rcases List.mem_cons.mp included with rfl|old
              · exact .inr (Origin.whole ⟨j,key,List.mem_cons_self⟩)
              exact .inl old
            exact .inl included
          exact .inr (later old)

theorem Valid.payloads (v : Valid dt doc fill) (mem : p ∈ Payloads.fields dt) :
    Payload doc.tokens p := by
  rw [Payloads.fields,v.head] at mem
  simp only at mem
  rcases payload_origin v.bytes mem with h|h
  · cases h
  exact h

end M0.Runtime.Fdt.Format
